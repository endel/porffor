// __memory layout__
// per object (16):
//  size (u16, 2)
//  capacity (u16, 2)
//  root flags (u8, 1):
//   inextensible - 0b0001
//   raw JSON - 0b0100
//   key index - 0b1000
//   on a cached prototype chain - 0b10000
//   key index stale - 0b100000
//   made an object as its prototype - 0b1000000
//  prototype type (u8, 1)
//  shape (u16, 2): id of the keys (0 = none: a dictionary of entries)
//  prototype (u32, 4)
//  values pointer (u32, 4): see __Porffor_object_valuesBytes, or for dictionaries the entries
// dictionaries have entries of 20:
//  key - hash (u32, 4)
//  key - value (u32, 4)
//  value (f64, 8) or accessor pair (u32, 4 each)
//  flags (u8, 1):
//   accessor - 0b0001
//   configurable - 0b0010
//   enumerable - 0b0100
//   writable - 0b1000
//  value - type (u8, 1)
//  key - type (u8, 1)
//  padding (u8, 1)
// 20-byte stride means the value payload is only 8-aligned every other entry: it needs unaligned loads/stores
// objects with a capacity of 16+ (a power of 2) keep a key index after their entries:
//  capacity * 2 u16 slots of entry index + 1 (0 empty), open addressed by key hash
//  packed 8 per 20 bytes so the gc, which scans whole entries blocks, reads zero flags/types

// hash key for hashmap
export const __Porffor_object_hashMix = (hash: i32, word: i32): i32 => {
  hash += word * 3266489917;
  hash = (hash << 17) | (hash >>> 15);
  return hash * 668265263;
};

export const __Porffor_object_hashAvalanche = (hash: i32): i32 => {
  hash = (hash ^ (hash >>> 15)) * 2246822519;
  hash = (hash ^ (hash >>> 13)) * 3266489917;
  return hash ^ (hash >>> 16);
};

export const __Porffor_object_hash = (key: any): i32 => {
  if (Porffor.comptime.flag`hasType.symbol`) {
    if (Porffor.type(key) == Porffor.TYPES.symbol) {
      // symbol, hash is unused so just return 0
      return 0;
    }
  }

  // bytestring or string, xxh32-based hash
  let p: i32 = Porffor.IR.ptr(key);
  const len: i32 = Porffor.IR.loadI32(key, 0);
  let hash: i32 = 374761393;

  if (Porffor.type(key) == Porffor.TYPES.string) {
    const stringEnd: i32 = p + len * 2;
    let word: i32 = 0;
    let shift: i32 = 0;

    while (p < stringEnd) {
      const chr: i32 = Porffor.IR.loadU16(p, 4);
      p += 2;

      word |= (chr & 0xFF) << shift;
      shift += 8;
      if (shift == 32) {
        hash = __Porffor_object_hashMix(hash, word);
        word = 0;
        shift = 0;
      }

      const high: i32 = chr >> 8;
      if (high != 0) {
        word |= high << shift;
        shift += 8;
        if (shift == 32) {
          hash = __Porffor_object_hashMix(hash, word);
          word = 0;
          shift = 0;
        }
      }
    }

    if (shift != 0) hash = __Porffor_object_hashMix(hash, word);
    return __Porffor_object_hashAvalanche(hash);
  }

  const end: i32 = p + len;
  while (p + 4 <= end) {
    hash = __Porffor_object_hashMix(hash, Porffor.IR.loadI32(p, 4));
    p += 4;
  }

  if (p != end) {
    const mask: i32 = (1 << ((end - p) * 8)) - 1;
    hash = __Porffor_object_hashMix(hash, Porffor.IR.loadI32(p, 4) & mask);
  }

  return __Porffor_object_hashAvalanche(hash);
};

export const __Porffor_object_writeKey = (ptr: i32, key: any, hash: i32): void => {
  Porffor.IR.storeI32(ptr, 0, hash);

  Porffor.IR.storeI32(ptr, 4, key);
  Porffor.IR.storeU8(ptr, 18, Porffor.type(key));
};

// capacity rounded up for a key index, 0 if too small or large for one
export const __Porffor_object_indexedCapacity = (capacity: i32): i32 => {
  if (Porffor.fastOr(capacity < 16, capacity > 32768)) return 0;
  let out: i32 = 16;
  while (out < capacity) out *= 2;
  return out;
};

export const __Porffor_object_new = (capacity: i32 = 4): object => {
  if (capacity > 8) capacity = ((capacity + 7) >> 3) << 3;
  const obj: object = Porffor.malloc(16 + __Porffor_object_valuesBytes(capacity));
  Porffor.IR.storeU16(obj, 0, 0);
  Porffor.IR.storeU16(obj, 2, capacity);
  Porffor.IR.storeU8(obj, 4, 0);
  Porffor.IR.storeU16(obj, 6, 1);
  Porffor.IR.storeU8(obj, 5, 0);
  Porffor.IR.storeI32(obj, 8, 0);
  Porffor.IR.storeI32(obj, 12, Porffor.IR.ptr(obj) + 16);
  return obj;
};

// the last prototype newFromProto made an object of, and its root shape
let newProtoLast: i32 = 0;
let newProtoShape: i32 = 0;

// new F(): F.prototype kept per site as [F, prototype] pairs, in an array a global holds (a gc root: F stays alive,
// so its record is not reused while cached). Only a prototype that cannot change is kept: non-writable and
// non-configurable data, as every class's is. A function's properties are in its underlying object, found through
// a hash table, and new Vec() read Vec.prototype that way every time
let newProtos: any = 0;
export const __Porffor_object_newProtoCached = (fn: any, site: i32): any => {
  const at: i32 = site * 2;
  if (Porffor.type(fn) == Porffor.TYPES.function) if (Porffor.IR.ptr(newProtos) != 0) {
    const cached: any = (newProtos as any[])[at];
    if (Porffor.type(cached) == Porffor.TYPES.function) if (Porffor.IR.ptr(cached) == Porffor.IR.ptr(fn)) return (newProtos as any[])[at + 1];
  }

  const proto: any = fn.prototype;
  if (Porffor.type(fn) == Porffor.TYPES.function) {
    const u: any = __Porffor_object_underlying(fn);
    if (Porffor.fastAnd(Porffor.type(u) == Porffor.TYPES.object, Porffor.IR.ptr(u) != 0)) {
      const slot: i32 = __Porffor_object_find(u, 'prototype', __Porffor_object_hash('prototype'));
      // not an accessor (0b0001), configurable (0b0010) or writable (0b1000)
      if (slot != 0) if ((__Porffor_object_slotFlags(u, slot - 1) & 0b1011) == 0) {
        if (Porffor.IR.ptr(newProtos) == 0) newProtos = Porffor.array.new(64);
        Porffor.c`porf_new_site_clear(${site});`;
        (newProtos as any[])[at] = fn;
        (newProtos as any[])[at + 1] = proto;
      }
    }
  }
  return proto;
};

// whether newProtos holds that function's prototype for the site
export const __Porffor_object_newProtoKept = (fn: any, site: i32): boolean => {
  if (Porffor.IR.ptr(newProtos) == 0) return false;
  const cached: any = (newProtos as any[])[site * 2];
  return Porffor.fastAnd(Porffor.type(cached) == Porffor.TYPES.function, Porffor.IR.ptr(cached) == Porffor.IR.ptr(fn));
};

// a fresh object of a constructor's prototype, for new: what setPrototype would make of a fresh object, without its
// walk (the prototype's root shape, the last one kept: a loop makes many of one class). A prototype that is not a
// plain object goes through setPrototype
export const __Porffor_object_newFromProto = (capacity: i32, proto: any): object => {
  const obj: object = __Porffor_object_new(capacity);
  if (Porffor.fastOr(Porffor.type(proto) != Porffor.TYPES.object, Porffor.IR.ptr(proto) == 0)) {
    // F.prototype = null: new F() has Object.prototype, as a fresh object does
    if (proto !== null) __Porffor_object_setPrototype(obj, proto);
    return obj;
  }
  let shape: i32 = newProtoShape;
  if (Porffor.IR.ptr(proto) != newProtoLast) {
    shape = __Porffor_object_shapeTransition(2, proto, Porffor.IR.ptr(proto), 0);
    newProtoLast = Porffor.IR.ptr(proto);
    newProtoShape = shape;
  }
  if (shape == 0) {
    __Porffor_object_setPrototype(obj, proto);
    return obj;
  }
  Porffor.IR.storeU16(obj, 6, shape);
  Porffor.IR.storeI32(obj, 8, proto);
  Porffor.IR.storeU8(obj, 5, Porffor.TYPES.object);
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, proto);
  return obj;
};

// The room an object is made with comes from the place that makes it: its site, a word of the unit's data holding
// the most values an object made there was seen to need (0 at first). An object that outgrows its room has its
// values moved apart from its header (ensureCapacity), and every read of it then touches two places in memory:
// birds' strokes of an animal are made by a literal with a spread, 17 values where the literal counted 12 and got
// room for 16, and a class's instances get room for the fields its own constructor names, not its parents'.
// The objects made lately are kept by address with their sites (newRecent, emptied at each collection: an address
// is another object's after one), so one that grows leaves its site the room it needed and the next made there
// has it at once.
let newRecent: i32 = 0;

export const __Porffor_object_newAt = (capacity: i32, site: i32): object => {
  if (newRecent == 0) newRecent = Porffor.malloc(1024);
  let hint: i32 = Porffor.IR.loadU16(site, 0);
  let off: i32 = 0;
  Porffor.c`${off} = porf_new_sites_is_off();`;
  if (off != 0) hint = 0;
  if (hint > capacity) capacity = hint;
  const obj: object = __Porffor_object_new(capacity);
  const at: i32 = newRecent + ((Porffor.IR.ptr(obj) >> 4) & 127) * 8;
  Porffor.IR.storeI32(at, 0, Porffor.IR.ptr(obj));
  Porffor.IR.storeI32(at, 4, site);
  return obj;
};

export const __Porffor_object_newFromProtoAt = (capacity: i32, proto: any, site: i32): object => {
  if (newRecent == 0) newRecent = Porffor.malloc(1024);
  let hint: i32 = Porffor.IR.loadU16(site, 0);
  let off: i32 = 0;
  Porffor.c`${off} = porf_new_sites_is_off();`;
  if (off != 0) hint = 0;
  if (hint > capacity) capacity = hint;
  const obj: object = __Porffor_object_newFromProto(capacity, proto);
  const at: i32 = newRecent + ((Porffor.IR.ptr(obj) >> 4) & 127) * 8;
  Porffor.IR.storeI32(at, 0, Porffor.IR.ptr(obj));
  Porffor.IR.storeI32(at, 4, site);
  return obj;
};

// new F() at a site, out of line: its object as newFromProtoAt makes it, and the site's entry of porf_new_cache filled
// when F's prototype is cached (newProtos holds F, keeping it alive) and the object got the prototype's root shape,
// so porf_new_site makes the next one inline
export const __Porffor_object_newSiteMiss = (capacity: i32, fn: any, site: i32, hint: i32): object => {
  const proto: any = __Porffor_object_newProtoCached(fn, site);
  const obj: object = __Porffor_object_newFromProtoAt(capacity, proto, hint);
  let ok: i32 = 0;
  if (Porffor.type(fn) == Porffor.TYPES.function) if (Porffor.type(proto) == Porffor.TYPES.object) if (Porffor.IR.ptr(newProtos) != 0) {
    const cached: any = (newProtos as any[])[site * 2];
    if (Porffor.type(cached) == Porffor.TYPES.function) if (Porffor.IR.ptr(cached) == Porffor.IR.ptr(fn))
      if (Porffor.IR.ptr(proto) == newProtoLast) if (newProtoShape != 0) if (Porffor.IR.loadU16(obj, 6) == newProtoShape) ok = 1;
  }
  const fp: i32 = Porffor.IR.ptr(fn);
  const pp: i32 = Porffor.IR.ptr(proto);
  const shape: i32 = newProtoShape;
  const recent: i32 = newRecent;
  Porffor.c`porf_new_site_fill(${site}, ${ok}, ${fp}, ${pp}, ${shape}, ${recent});`;
  return obj;
};

export const __Porffor_object_entriesPtr = (obj: any): i32 => {
  return Porffor.IR.loadI32(obj, 12);
};

export const __Porffor_object_ensureCapacity = (obj: any, needed: i32): i32 => {
  let capacity: i32 = Porffor.IR.loadU16(obj, 2);
  const entriesPtr: i32 = Porffor.IR.loadI32(obj, 12);
  if (needed <= capacity) return entriesPtr;

  if (capacity == 0) capacity = 1;
  while (capacity < needed) capacity *= 2;
  if (Porffor.IR.loadU16(obj, 6) != 0) {
    // the place that made it learns the room it needed (to 64 values: more is a table, not a record)
    if (newRecent != 0) {
      const at: i32 = newRecent + ((Porffor.IR.ptr(obj) >> 4) & 127) * 8;
      if (Porffor.IR.loadI32(at, 0) == Porffor.IR.ptr(obj)) {
        const site: i32 = Porffor.IR.loadI32(at, 4);
        const want: i32 = ((needed + 7) >> 3) << 3;
        if (want <= 64) if (want > Porffor.IR.loadU16(site, 0)) Porffor.IR.storeU16(site, 0, want);
      }
    }
    // copied slot by slot so slots past the size stay zero for the gc's whole-block scans
    if (capacity > 8) capacity = ((capacity + 7) >> 3) << 3;
    const values: i32 = Porffor.malloc(__Porffor_object_valuesBytes(capacity));
    const count: i32 = Porffor.IR.loadU16(obj, 0);
    for (let i: i32 = 0; i < count; i++) {
      Porffor.IR.storeF64(__Porffor_object_valueAt(values, i), 0, Porffor.IR.loadF64(__Porffor_object_valueAt(entriesPtr, i), 0));
      Porffor.IR.storeU8(__Porffor_object_typeAt(values, i), 0, Porffor.IR.loadU8(__Porffor_object_typeAt(entriesPtr, i), 0));
    }
    Porffor.IR.storeU16(obj, 2, capacity);
    Porffor.IR.storeI32(obj, 12, values);
    Porffor.IR.gcBarrier(obj, Porffor.TYPES.object);
    return values;
  }
  const indexed: i32 = __Porffor_object_indexedCapacity(capacity);
  if (indexed != 0) capacity = indexed;

  const newEntriesPtr: i32 = Porffor.malloc(capacity * (indexed != 0 ? 25 : 20));
  const size: i32 = Porffor.IR.loadU16(obj, 0);
  if (size > 0) {
    Porffor.IR.copy(newEntriesPtr, entriesPtr, size * 20);
  }

  Porffor.IR.storeU16(obj, 2, capacity);
  Porffor.IR.storeI32(obj, 12, newEntriesPtr);
  if (indexed != 0) {
    Porffor.IR.storeU8(obj, 4, Porffor.IR.loadU8(obj, 4) | 0b1000);
    __Porffor_object_rebuildIndex(obj);
  } else if (Porffor.IR.loadU8(obj, 4) & 0b1000) {
    Porffor.IR.storeU8(obj, 4, Porffor.IR.loadU8(obj, 4) & 0b11010111);
  }
  Porffor.IR.gcBarrier(obj, Porffor.TYPES.object);
  return newEntriesPtr;
};

// set once Object.prototype or Array.prototype (flag 0b0010) may have index keys: until then holes skip prototype lookups
let indexKeysUsed: i32 = 0;
export const __Porffor_object_indexKeysUsed = (): i32 => indexKeysUsed;

// shaped objects keep only values, their shape's descriptors hold the keys
// shape node (24):
//  key hash (i32, 4), parent (u16, 2), key count (u16, 2), descriptors (u32, 4), key index (u32, 4, 0 until built),
//  key (u32, 4), flags (u8, 1), key type (u8, 1)
// roots: 1 empty, 2 object prototypes (keyed by the prototype ptr), 3 other prototypes
// descriptors (shared down a chain, children append): used (u32, 4), capacity (u32, 4), then per key (12):
//  hash (i32, 4), key (u32, 4), flags (u8, 1), key type (u8, 1)
let shapeTable: i32 = 0;
let shapeCount: i32 = 0;
// number of roots given to prototypes without a constructor
let plainProtoRoots: i32 = 0;
let shapeCap: i32 = 0;

// transitions in an open addressed table of child ids (u16), keyed by (parent, key hash, flags)
let shapeHash: i32 = 0;
let shapeHashCap: i32 = 0;

export const __Porffor_object_shapeHashSlot = (shape: i32, hash: i32, flags: i32): i32 => {
  return __Porffor_object_hashAvalanche(hash ^ (shape << 16) ^ (flags << 8)) & (shapeHashCap - 1);
};

export const __Porffor_object_shapeDescriptors = (shape: i32): i32 => Porffor.IR.loadI32(shapeTable + shape * 24, 8);

export const __Porffor_object_shapeHasIndexKey = (shape: i32): i32 => Porffor.IR.loadU8(shapeTable + shape * 24, 22);

// child of shape adding key with flags (the prototype for roots 2 and 3), 0 when out of shapes, symbols by pointer
export const __Porffor_object_shapeTransition = (shape: i32, key: any, hash: i32, flags: i32): i32 => {
  let id: i32 = hash;
  if (Porffor.type(key) == Porffor.TYPES.symbol) id = Porffor.IR.ptr(key);
  if (shapeTable == 0) {
    shapeCap = 1024;
    shapeCount = 4;
    shapeTable = Porffor.malloc(shapeCap * 24);
    shapeHashCap = 4096;
    shapeHash = Porffor.malloc(shapeHashCap * 2);
  }

  let slot: i32 = __Porffor_object_shapeHashSlot(shape, id, flags);
  while (true) {
    const child: i32 = Porffor.IR.loadU16(shapeHash + slot * 2, 0);
    if (child == 0) break;
    const node: i32 = shapeTable + child * 24;
    if (Porffor.fastAnd(Porffor.IR.loadU16(node, 4) == shape, Porffor.IR.loadI32(node, 0) == id, Porffor.IR.loadU8(node, 20) == flags)) {
      if (Porffor.fastOr(shape == 2, shape == 3, Porffor.IR.loadI32(node, 16) == Porffor.IR.ptr(key))) return child;
      const keyType: i32 = Porffor.IR.loadU8(node, 21);
      if (Porffor.fastAnd(Porffor.type(key) != Porffor.TYPES.symbol, keyType != Porffor.TYPES.symbol)) if (Porffor.strcmp(key, Porffor.as(Porffor.IR.loadI32(node, 16), keyType))) return child;
    }
    slot = (slot + 1) & (shapeHashCap - 1);
  }

  if (shapeCount >= 65535) return 0;
  // a key whose hash the shape already has makes a dictionary, shapes can't tell them apart
  if (Porffor.fastAnd(shape != 2, shape != 3)) if (__Porffor_object_shapeFind(shape, hash) != 0) return 0;
  // prototypes without a constructor get a root from their second object, capped so Object.create(obj) can't exhaust shapes
  if (shape == 2) if (Porffor.IR.ptr(key) != 0) if (__Porffor_object_find(key, 'constructor', __Porffor_object_hash('constructor')) == 0) {
    const protoFlags: i32 = Porffor.IR.loadU8(key, 4);
    if ((protoFlags & 0b1000000) == 0) {
      Porffor.IR.storeU8(key, 4, protoFlags | 0b1000000);
      return 0;
    }
    if (plainProtoRoots >= 2048) return 0;
    plainProtoRoots++;
  }
  if (shapeCount >= shapeCap) {
    const newTable: i32 = Porffor.malloc(shapeCap * 48);
    Porffor.IR.copy(newTable, shapeTable, shapeCap * 24);
    shapeTable = newTable;
    shapeCap *= 2;
  }

  const parent: i32 = shapeTable + shape * 24;
  const child: i32 = shapeCount++;
  const node: i32 = shapeTable + child * 24;
  Porffor.IR.storeI32(node, 0, id);
  Porffor.IR.storeU16(node, 4, shape);
  Porffor.IR.storeU8(node, 20, flags);
  Porffor.IR.storeU16(shapeHash + slot * 2, 0, child);

  if (Porffor.fastAnd(shape != 2, shape != 3)) {
    const count: i32 = Porffor.IR.loadU16(parent, 6);
    Porffor.IR.storeI32(node, 16, Porffor.IR.ptr(key));
    Porffor.IR.storeU8(node, 21, Porffor.type(key));
    Porffor.IR.storeU16(node, 6, count + 1);
    Porffor.IR.storeU8(node, 22, Porffor.fastOr(Porffor.IR.loadU8(parent, 22) != 0, __Porffor_array_propertyKeyIndex(key) != -1));

    // append to the parent's descriptors while they end at it, else copy its prefix
    let desc: i32 = Porffor.IR.loadI32(parent, 8);
    if (Porffor.fastOr(desc == 0, Porffor.IR.loadI32(desc, 0) != count, Porffor.IR.loadI32(desc, 4) == count)) {
      let cap: i32 = count * 2;
      if (cap < 4) cap = 4;
      const newDesc: i32 = Porffor.malloc(8 + cap * 12);
      if (count > 0) Porffor.IR.copy(newDesc + 8, desc + 8, count * 12);
      Porffor.IR.storeI32(newDesc, 4, cap);
      desc = newDesc;
    }

    const d: i32 = desc + 8 + count * 12;
    Porffor.IR.storeI32(d, 0, hash);
    Porffor.IR.storeI32(d, 4, Porffor.IR.ptr(key));
    Porffor.IR.storeU8(d, 8, flags);
    Porffor.IR.storeU8(d, 9, Porffor.type(key));
    Porffor.IR.storeI32(desc, 0, count + 1);
    Porffor.IR.storeI32(node, 8, desc);
  }


  // keep under half full: rehash every shape but the roots
  if (shapeCount * 2 > shapeHashCap) {
    shapeHashCap *= 2;
    shapeHash = Porffor.malloc(shapeHashCap * 2);
    for (let i: i32 = 4; i < shapeCount; i++) {
      const base: i32 = shapeTable + i * 24;
      let s2: i32 = __Porffor_object_shapeHashSlot(Porffor.IR.loadU16(base, 4), Porffor.IR.loadI32(base, 0), Porffor.IR.loadU8(base, 20));
      while (Porffor.IR.loadU16(shapeHash + s2 * 2, 0) != 0) s2 = (s2 + 1) & (shapeHashCap - 1);
      Porffor.IR.storeU16(shapeHash + s2 * 2, 0, i);
    }
  }
  return child;
};

// index + 1 of hash in a shape's keys, 0 if absent, 12+ keys via a lazily built index
export const __Porffor_object_shapeFind = (shape: i32, hash: i32): i32 => {
  // no keys, and no table before the first transition
  if (shape == 1) return 0;
  const node: i32 = shapeTable + shape * 24;
  const count: i32 = Porffor.IR.loadU16(node, 6);
  if (count >= 12) return __Porffor_object_shapeFindIndexed(node, count, hash);
  const desc: i32 = Porffor.IR.loadI32(node, 8) + 8;
  for (let i: i32 = 0; i < count; i++) {
    if (Porffor.IR.loadI32(desc + i * 12, 0) == hash) return i + 1;
  }
  return 0;
};

export const __Porffor_object_shapeFindIndexed = (node: i32, count: i32, hash: i32): i32 => {
  const desc: i32 = Porffor.IR.loadI32(node, 8);
  let index: i32 = Porffor.IR.loadI32(node, 12);
  let mask: i32 = 32;
  while (mask < count * 2) mask *= 2;
  mask -= 1;
  if (index == 0) {
    index = Porffor.malloc((mask + 1) * 2);
    for (let i: i32 = 0; i < count; i++) {
      let s: i32 = Porffor.IR.loadI32(desc + 8 + i * 12, 0) & mask;
      while (Porffor.IR.loadU16(index + s * 2, 0) != 0) s = (s + 1) & mask;
      Porffor.IR.storeU16(index + s * 2, 0, i + 1);
    }
    Porffor.IR.storeI32(node, 12, index);
  }

  let s: i32 = hash & mask;
  while (true) {
    const i: i32 = Porffor.IR.loadU16(index + s * 2, 0);
    if (i == 0) return 0;
    if (Porffor.IR.loadI32(desc + 8 + (i - 1) * 12, 0) == hash) return i;
    s = (s + 1) & mask;
  }
};

// values: groups of 8 slots, 8 types (u8) then 8 values (f64), up to 8 slots as one partial group
export const __Porffor_object_valuesBytes = (capacity: i32): i32 => {
  if (capacity <= 8) return 8 + capacity * 8;
  return capacity * 9;
};

export const __Porffor_object_valueAt = (values: i32, i: i32): i32 => values + 8 + i * 8 + ((i >> 3) << 3);
export const __Porffor_object_typeAt = (values: i32, i: i32): i32 => values + i + ((i >> 3) << 6);

// accessor slots hold their getter and setter (u32 each) as their value, with this type
export const __Porffor_object_accessorType = (): i32 => 255;

// to 20 byte entries (shape 0), for anything shapes do not describe
export const __Porffor_object_dictionary = (obj: any): void => {
  const shape: i32 = Porffor.IR.loadU16(obj, 6);
  if (shape == 0) return;
  __Porffor_object_icInvalidate(obj);

  const size: i32 = Porffor.IR.loadU16(obj, 0);
  const desc: i32 = __Porffor_object_shapeDescriptors(shape);
  const entries: i32 = __Porffor_object_valuesToEntries(obj);
  for (let i: i32 = 0; i < size; i++) {
    const entryPtr: i32 = entries + i * 20;
    const d: i32 = desc + 8 + i * 12;
    Porffor.IR.storeI32(entryPtr, 0, Porffor.IR.loadI32(d, 0));
    Porffor.IR.storeI32(entryPtr, 4, Porffor.IR.loadI32(d, 4));
    Porffor.IR.storeU8(entryPtr, 16, Porffor.IR.loadU8(d, 8));
    Porffor.IR.storeU8(entryPtr, 18, Porffor.IR.loadU8(d, 9));
  }
  Porffor.IR.gcBarrier(obj, Porffor.TYPES.object);
};

// shaped values to entries without keys or flags, which the caller writes before its gc barrier
export const __Porffor_object_valuesToEntries = (obj: any): i32 => {
  const size: i32 = Porffor.IR.loadU16(obj, 0);
  const values: i32 = Porffor.IR.loadI32(obj, 12);
  let capacity: i32 = 4;
  while (capacity < size) capacity *= 2;
  const indexed: i32 = __Porffor_object_indexedCapacity(capacity);
  if (indexed != 0) capacity = indexed;

  const entries: i32 = Porffor.malloc(capacity * (indexed != 0 ? 25 : 20));
  for (let i: i32 = 0; i < size; i++) {
    const entryPtr: i32 = entries + i * 20;
    Porffor.IR.storeUnF64(entryPtr, 8, Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0));
    Porffor.IR.storeU8(entryPtr, 17, Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
  }

  Porffor.IR.storeU16(obj, 2, capacity);
  Porffor.IR.storeI32(obj, 12, entries);
  Porffor.IR.storeU16(obj, 6, 0);
  if (indexed != 0) Porffor.IR.storeU8(obj, 4, Porffor.IR.loadU8(obj, 4) | 0b101000);
  return entries;
};

// slot index + 1 of a key in either layout, 0 if absent
export const __Porffor_object_find = (obj: any, key: any, hash: i32): i32 => {
  if (Porffor.IR.ptr(obj) == 0) return 0;
  const shape: i32 = Porffor.IR.loadU16(obj, 6);
  if (shape == 0) {
    const entryPtr: i32 = __Porffor_object_lookupEntry(obj, key, hash);
    if (entryPtr == 0) return 0;
    return (entryPtr - Porffor.IR.loadI32(obj, 12)) / 20 + 1;
  }

  if (Porffor.comptime.flag`hasType.symbol`) {
    if (Porffor.type(key) == Porffor.TYPES.symbol) {
      const count: i32 = Porffor.IR.loadU16(obj, 0);
      const desc: i32 = __Porffor_object_shapeDescriptors(shape);
      for (let i: i32 = 0; i < count; i++) {
        const d: i32 = desc + 8 + i * 12;
        if (Porffor.fastAnd(Porffor.IR.loadI32(d, 4) == Porffor.IR.ptr(key), Porffor.IR.loadU8(d, 9) == Porffor.TYPES.symbol)) return i + 1;
      }
      return 0;
    }
  }
  // shapes find keys by hash, which another key can share (no shape holds both)
  const i: i32 = __Porffor_object_shapeFind(shape, hash);
  if (i != 0) {
    const d: i32 = __Porffor_object_shapeDescriptors(shape) + 8 + (i - 1) * 12;
    if (Porffor.IR.loadI32(d, 4) != Porffor.IR.ptr(key)) if (!Porffor.strcmp(key, Porffor.as(Porffor.IR.loadI32(d, 4), Porffor.IR.loadU8(d, 9)))) return 0;
  }
  return i;
};

export const __Porffor_object_slotFlags = (obj: any, i: i32): i32 => {
  const shape: i32 = Porffor.IR.loadU16(obj, 6);
  if (shape == 0) return Porffor.IR.loadU8(Porffor.IR.loadI32(obj, 12) + i * 20, 16);
  return Porffor.IR.loadU8(__Porffor_object_shapeDescriptors(shape) + 8 + i * 12, 8);
};

export const __Porffor_object_slotHash = (obj: any, i: i32): i32 => {
  const shape: i32 = Porffor.IR.loadU16(obj, 6);
  if (shape == 0) return Porffor.IR.loadI32(Porffor.IR.loadI32(obj, 12) + i * 20, 0);
  return Porffor.IR.loadI32(__Porffor_object_shapeDescriptors(shape) + 8 + i * 12, 0);
};

export const __Porffor_object_slotKey = (obj: any, i: i32): any => {
  const shape: i32 = Porffor.IR.loadU16(obj, 6);
  if (shape == 0) {
    const entryPtr: i32 = Porffor.IR.loadI32(obj, 12) + i * 20;
    return Porffor.as(Porffor.IR.loadI32(entryPtr, 4), Porffor.IR.loadU8(entryPtr, 18));
  }
  const d: i32 = __Porffor_object_shapeDescriptors(shape) + 8 + i * 12;
  return Porffor.as(Porffor.IR.loadI32(d, 4), Porffor.IR.loadU8(d, 9));
};

// address of a slot's value (or accessor pair), its type at +9 for entries
export const __Porffor_object_slotPtr = (obj: any, i: i32): i32 => {
  if (Porffor.IR.loadU16(obj, 6) == 0) return Porffor.IR.loadI32(obj, 12) + i * 20 + 8;
  return __Porffor_object_valueAt(Porffor.IR.loadI32(obj, 12), i);
};

export const __Porffor_object_slotValue = (obj: any, i: i32): any => {
  if (Porffor.IR.loadU16(obj, 6) == 0) return __Porffor_object_readValue(Porffor.IR.loadI32(obj, 12) + i * 20);
  const values: i32 = Porffor.IR.loadI32(obj, 12);
  return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
};


export const __Porffor_rope_flat = (value: any): any => {
  if (Porffor.type(value) != Porffor.TYPES.__porffor_rope) return value;
  let out: any = value;
  Porffor.c`${out} = porf_rope_flat(${value});`;
  return out;
};

// string a + b, may extend a in place: strseal before it escapes
export const __Porffor_strappend = (a: any, b: any): any => {
  let out: any = a;
  Porffor.c`${out} = porf_str_append(${a}, ${b});`;
  return out;
};

// string a + number b in place, else a normal +
export const __Porffor_numappend = (a: any, b: any): any => {
  if (Porffor.fastAnd((Porffor.type(a) | 0b10000000) == Porffor.TYPES.bytestring, Porffor.type(b) == Porffor.TYPES.number)) return __Porffor_strappend(a, __ecma262_ToString(b));
  return __Porffor_add(a, b);
};

export const __Porffor_strseal = (a: any): any => {
  Porffor.c`porf_str_seal(${a});`;
  return a;
};

// obj[key] += b: strings may become or extend ropes, which only own data properties keep
export const __Porffor_rope_add = (a: any, b: any): any => {
  if ((Porffor.type(b) | 0b10000000) == Porffor.TYPES.bytestring) {
    let out: any = a;
    Porffor.c`${out} = porf_rope_add(${a}, ${b});`;
    return out;
  }
  return __Porffor_add(__Porffor_rope_flat(a), b);
};

// a dictionary's rope as stored, shaped objects never hold one so they take the inline cache
export const __Porffor_object_getAppend = (obj: any, key: any, hash: i32, ic: i32): any => {
  if (Porffor.fastAnd(Porffor.type(obj) == Porffor.TYPES.object, Porffor.IR.ptr(obj) != 0) && Porffor.IR.loadU16(obj, 6) == 0) {
    const slot: i32 = __Porffor_object_find(obj, key, hash);
    const entryPtr: i32 = Porffor.IR.loadI32(obj, 12) + (slot - 1) * 20;
    if (slot != 0 && (Porffor.IR.loadU8(entryPtr, 16) & 0b0001) == 0) return Porffor.as(Porffor.IR.loadUnF64(entryPtr, 8), Porffor.IR.loadU8(entryPtr, 17));
  }
  if (ic != 0) return __Porffor_object_get_ic(obj, Porffor.IR.ptr(key), ic);
  return __Porffor_object_get_withHash(obj, key, hash);
};

export const __Porffor_object_setAppend = (obj: any, key: any, hash: i32, value: any, strict: i32): any => {
  if (Porffor.fastAnd(Porffor.type(obj) == Porffor.TYPES.object, Porffor.IR.ptr(obj) != 0)) {
    const slot: i32 = __Porffor_object_find(obj, key, hash);
    if (Porffor.fastAnd(slot != 0, (__Porffor_object_slotFlags(obj, slot - 1) & 0b1001) == 0b1000)) {
      // only dictionaries hold ropes, so shaped reads and inline caches never check
      __Porffor_object_dictionary(obj);
      __Porffor_object_slotWrite(obj, slot - 1, value);
      return value;
    }
  }
  value = __Porffor_rope_flat(value);
  if (strict) return __Porffor_object_setStrict_withHash(obj, key, value, hash);
  return __Porffor_object_set_withHash(obj, key, value, hash);
};

export const __Porffor_object_slotWrite = (obj: any, i: i32, value: any): void => {
  if (Porffor.IR.loadU16(obj, 6) == 0) {
    const entryPtr: i32 = Porffor.IR.loadI32(obj, 12) + i * 20;
    Porffor.IR.storeUnF64(entryPtr, 8, value);
    Porffor.IR.storeU8(entryPtr, 17, Porffor.type(value));
  } else {
    const values: i32 = Porffor.IR.loadI32(obj, 12);
    Porffor.IR.storeF64(__Porffor_object_valueAt(values, i), 0, value);
    Porffor.IR.storeU8(__Porffor_object_typeAt(values, i), 0, Porffor.type(value));
  }
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, value);
};

export const __Porffor_object_slotGetter = (obj: any, i: i32): Function|undefined => {
  const out: Function = Porffor.IR.loadI32(__Porffor_object_slotPtr(obj, i), 0);
  if (Porffor.IR.ptr(out) == 0) return undefined;
  return out;
};

export const __Porffor_object_slotSetter = (obj: any, i: i32): Function|undefined => {
  const out: Function = Porffor.IR.loadI32(__Porffor_object_slotPtr(obj, i), 4);
  if (Porffor.IR.ptr(out) == 0) return undefined;
  return out;
};

export const __Porffor_object_slotRead = (obj: any, i: i32, receiver: any): any => {
  if (__Porffor_object_slotFlags(obj, i) & 0b0001) {
    const get: Function = __Porffor_object_slotGetter(obj, i);
    if (Porffor.IR.ptr(get) == 0) return undefined;
    return Porffor.callThis(get, receiver);
  }
  return __Porffor_object_slotValue(obj, i);
};

// adds an absent key with flags, returns its index (the caller writes the value or accessor pair)
export const __Porffor_object_add = (obj: any, key: any, hash: i32, flags: i32): i32 => {
  __Porffor_object_icInvalidate(obj);
  if (Porffor.IR.loadU8(obj, 4) & 0b0010) {
    const keyType: i32 = Porffor.type(key);
    if (Porffor.fastOr(keyType == Porffor.TYPES.string, keyType == Porffor.TYPES.bytestring)) {
      const keyPtr: i32 = Porffor.IR.ptr(key);
      if (Porffor.IR.loadI32(keyPtr, 0) > 0) {
        let c: i32 = Porffor.IR.loadU8(keyPtr, 4);
        if (keyType == Porffor.TYPES.string) c = Porffor.IR.loadU16(keyPtr, 4);
        if (Porffor.fastAnd(c >= 48, c <= 57)) indexKeysUsed = 1;
      }
    }
  }

  const size: i32 = Porffor.IR.loadU16(obj, 0);
  const shape: i32 = Porffor.IR.loadU16(obj, 6);
  if (shape != 0) {
    // objects grown key by key past 256 are used as dictionaries (three.js materials have 65 to 120 keys): maps
    // keyed by ids would use the shapes up. Not a constructor's prototype (it has `constructor`), to 2048 keys:
    // porth's WebGL context has 129 methods and 552 constants on its own, and as a dictionary it had no shape for a
    // site's entry to hold, so every gl.method read took the cache's slowest path (icSlow, icEntry, slotRead)
    let next: i32 = 0;
    let grow: boolean = size < 256;
    if (!grow) if (size < 2048) grow = __Porffor_object_find(obj, 'constructor', __Porffor_object_hash('constructor')) != 0;
    if (grow) next = __Porffor_object_shapeTransition(shape, key, hash, flags);
    if (next != 0) {
      const values: i32 = __Porffor_object_ensureCapacity(obj, size + 1);
      Porffor.IR.storeU8(__Porffor_object_typeAt(values, size), 0, 0);
      Porffor.IR.storeU16(obj, 0, size + 1);
      Porffor.IR.storeU16(obj, 6, next);
      return size;
    }
    __Porffor_object_dictionary(obj);
  }

  const entryPtr: i32 = __Porffor_object_ensureCapacity(obj, size + 1) + size * 20;
  Porffor.IR.storeU16(obj, 0, size + 1);
  __Porffor_object_writeKey(entryPtr, key, hash);
  Porffor.IR.storeU8(entryPtr, 16, flags);
  Porffor.IR.storeU8(entryPtr, 17, 0);
  __Porffor_object_indexAppend(obj, size, hash);
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, key);
  return size;
};

// changed flags make a shaped object a dictionary
export const __Porffor_object_setSlotFlags = (obj: any, i: i32, flags: i32): void => {
  if (Porffor.IR.loadU16(obj, 6) != 0) {
    if (__Porffor_object_slotFlags(obj, i) == flags) return;
    __Porffor_object_dictionary(obj);
  }
  __Porffor_object_icInvalidate(obj);
  Porffor.IR.storeU8(Porffor.IR.loadI32(obj, 12) + i * 20, 16, flags);
};

// object literal sites: values were stored directly, the shape of their keys is cached per site
export const __Porffor_object_literalShape = (obj: any, slot: i32, keys: any[]): void => {
  let shape: i32 = 1;
  for (let i: i32 = 0; i < keys.length; i++) {
    const key: any = keys[i];
    shape = __Porffor_object_shapeTransition(shape, key, __Porffor_object_hash(key), 0b1110);
    if (shape == 0) break;
  }

  if (shape != 0) {
    Porffor.IR.storeI32(slot, 0, shape);
    Porffor.IR.storeU16(obj, 6, shape);
    return;
  }

  // out of shapes: entries from the stored values
  const size: i32 = Porffor.IR.loadU16(obj, 0);
  const entries: i32 = __Porffor_object_valuesToEntries(obj);
  for (let i: i32 = 0; i < size; i++) {
    const entryPtr: i32 = entries + i * 20;
    const key: any = keys[i];
    __Porffor_object_writeKey(entryPtr, key, __Porffor_object_hash(key));
    Porffor.IR.storeU8(entryPtr, 16, 0b1110);
  }
  Porffor.IR.gcBarrier(obj, Porffor.TYPES.object);
};

// bumped by key, accessor or prototype changes to objects flagged as on a cached chain
let icEpoch: i32 = 0;

export const __Porffor_object_icEpoch = (): i32 => icEpoch;

// The sites whose inline prototype part (icFastProto) holds what only the epoch keeps true: data further up the chain
// than the receiver's own prototype, a key absent from the whole chain. The code at a site does not read the epoch:
// when it moves these entries are emptied instead (0x2000 in a site's word 21: it is in the list)
let icBound: i32 = 0;
let icBoundCount: i32 = 0;
// what an absent key's inline entry names as its holder: no object, 32 bytes laid out as one of shape 0xffff whose
// first slot holds undefined
let icAbsent: i32 = 0;

export const __Porffor_object_icBump = (): void => {
  icEpoch += 1;
  for (let i: i32 = 0; i < icBoundCount; i++) {
    const slot: i32 = Porffor.IR.loadI32(icBound + i * 4, 0);
    Porffor.IR.storeU16(slot, 84, Porffor.IR.loadU16(slot, 84) & 0xdfff);
    Porffor.IR.storeI32(__Porffor_object_icFastProtoAt(slot), 0, -1);
  }
  icBoundCount = 0;
};

export const __Porffor_object_icInvalidate = (obj: any): void => {
  if (Porffor.IR.loadU8(obj, 4) & 0b10000) __Porffor_object_icBump();
};

export const __Porffor_object_icFlagProto = (obj: any): void => {
  const flags: i32 = Porffor.IR.loadU8(obj, 4);
  if ((flags & 0b10000) == 0) {
    Porffor.IR.storeU8(obj, 4, flags | 0b10000);
    __Porffor_object_icBump();
  }
};

// flags every prototype of a plain object, false if the chain has anything but objects
export const __Porffor_object_icFlagChain = (obj: any): boolean => {
  const protoType: i32 = Porffor.IR.loadU8(obj, 5);
  if (Porffor.fastAnd(protoType != Porffor.TYPES.object, protoType != Porffor.TYPES.undefined)) return false;
  let proto: any = protoType == Porffor.TYPES.undefined ? __Object_prototype : Porffor.as(Porffor.IR.loadI32(obj, 8), Porffor.TYPES.object);
  let last: any = proto;
  while (true) {
    if (Porffor.fastOr(Porffor.type(proto) != Porffor.TYPES.object, Porffor.IR.ptr(proto) == 0)) return Porffor.IR.ptr(proto) == 0;
    __Porffor_object_icFlagProto(proto);
    proto = __Porffor_object_getPrototype(proto);
    if (Porffor.type(proto) == Porffor.TYPES.undefined) proto = __Object_prototype;
    if (Porffor.IR.ptr(proto) == Porffor.IR.ptr(last)) return true;
    last = proto;
  }
};

// whether a prototype of a plain object has the key, its chain walked as icFlagChain walks it: a store that adds the
// key is cached only when none does (an accessor there would take the store), and stays cached while the chain does
// not change (a change to a flagged prototype moves icEpoch)
export const __Porffor_object_chainHasKey = (obj: any, key: any, hash: i32): boolean => {
  const protoType: i32 = Porffor.IR.loadU8(obj, 5);
  let proto: any = protoType == Porffor.TYPES.undefined ? __Object_prototype : Porffor.as(Porffor.IR.loadI32(obj, 8), Porffor.TYPES.object);
  let last: any = proto;
  while (true) {
    if (Porffor.fastOr(Porffor.type(proto) != Porffor.TYPES.object, Porffor.IR.ptr(proto) == 0)) return false;
    if (__Porffor_object_find(proto, key, hash) != 0) return true;
    proto = __Porffor_object_getPrototype(proto);
    if (Porffor.type(proto) == Porffor.TYPES.undefined) proto = __Object_prototype;
    if (Porffor.IR.ptr(proto) == Porffor.IR.ptr(last)) return false;
    last = proto;
  }
};

export const __Porffor_object_indexSlot = (index: i32, n: i32): i32 => index + (n >> 3) * 20 + (n & 7) * 2;

export const __Porffor_object_rebuildIndex = (obj: any): void => {
  const size: i32 = Porffor.IR.loadU16(obj, 0);
  const capacity: i32 = Porffor.IR.loadU16(obj, 2);
  const entriesPtr: i32 = Porffor.IR.loadI32(obj, 12);
  const index: i32 = entriesPtr + capacity * 20;
  const mask: i32 = capacity * 2 - 1;
  Porffor.IR.fill(index, 0, capacity * 5);
  for (let i: i32 = 0; i < size; i++) {
    let slot: i32 = Porffor.IR.loadI32(entriesPtr + i * 20, 0) & mask;
    while (Porffor.IR.loadU16(__Porffor_object_indexSlot(index, slot), 0) != 0) slot = (slot + 1) & mask;
    Porffor.IR.storeU16(__Porffor_object_indexSlot(index, slot), 0, i + 1);
  }
  Porffor.IR.storeU8(obj, 4, Porffor.IR.loadU8(obj, 4) & 0b11011111);
};

// entry i was just added: index it if the index is current
export const __Porffor_object_indexAppend = (obj: any, i: i32, hash: i32): void => {
  if ((Porffor.IR.loadU8(obj, 4) & 0b101000) != 0b1000) return;
  const capacity: i32 = Porffor.IR.loadU16(obj, 2);
  const index: i32 = Porffor.IR.loadI32(obj, 12) + capacity * 20;
  const mask: i32 = capacity * 2 - 1;
  let slot: i32 = hash & mask;
  while (Porffor.IR.loadU16(__Porffor_object_indexSlot(index, slot), 0) != 0) slot = (slot + 1) & mask;
  Porffor.IR.storeU16(__Porffor_object_indexSlot(index, slot), 0, i + 1);
};

// internal adds (builtin objects, string index props) of an absent key and its value
export const __Porffor_object_fastAdd = (obj: any, key: any, value: any, flags: i32): void => {
  const i: i32 = __Porffor_object_add(obj, key, __Porffor_object_hash(key), flags);
  __Porffor_object_slotWrite(obj, i, value);
};

export const __Porffor_object_readValue = (entryPtr: i32): any => {
  const value: any = Porffor.as(Porffor.IR.loadUnF64(entryPtr, 8), Porffor.IR.loadU8(entryPtr, 17));
  if (Porffor.comptime.flag`hasFunc.__Porffor_rope_add`) {
    if (Porffor.type(value) == Porffor.TYPES.__porffor_rope) return __Porffor_rope_flat(value);
  }
  return value;
};

// store underlying (real) objects for hidden types
let underlyingStore: i32 = 0;
let underlyingBuckets: i32 = 0;
let underlyingBucketsCap: i32 = 0;

export const __Porffor_underlyingInsertEntry = (base: i32, index: i32): void => {
  let hash: i32 = Porffor.IR.ptr(Porffor.IR.loadJv(base, 0));
  hash = hash >>> 3;
  hash ^= hash >>> 16;
  hash *= 0x7feb352d;
  hash ^= hash >>> 15;
  hash ^= Porffor.IR.loadU8(base, 12);

  let slot: i32 = hash & (underlyingBucketsCap - 1);
  while (true) {
    if (Porffor.IR.loadI32(underlyingBuckets + slot * 4, 0) == 0) {
      Porffor.IR.storeI32(underlyingBuckets + slot * 4, 0, index + 1);
      return;
    }

    slot = (slot + 1) & (underlyingBucketsCap - 1);
  }
};

export const __Porffor_underlyingRebuild = (): void => {
  let len: i32 = Porffor.IR.loadI32(underlyingStore, 0);
  // room to double before inserts rebuild again
  let cap: i32 = 16;
  while (cap * 3 < (len + 1) * 8) cap *= 2;

  underlyingBuckets = Porffor.malloc(cap * 4);
  Porffor.IR.fill(underlyingBuckets, 0, cap * 4);
  underlyingBucketsCap = cap;

  len = Porffor.IR.loadI32(underlyingStore, 0);

  for (let i: i32 = 0; i < len; i++) {
    __Porffor_underlyingInsertEntry(underlyingStore + 8 + i * 16, i);
  }
};

export const __Porffor_object_underlyingPtr = (_obj: any): i32 => {
  const objType: i32 = Porffor.type(_obj);
  // arrays cache their underlying object in header slot 12
  if (objType == Porffor.TYPES.array) return Porffor.IR.loadI32(_obj, 12);
  if (underlyingStore == 0) return 0;
  // no value of this type was ever given one (a Map has none unless a property was set on one): `map.get(k)` asks
  // this before it calls Map.prototype.get, and the table below is a cache miss among every function's entry
  let hasType: i32 = 0;
  Porffor.c`${hasType} = (porf_underlying_types[((u32)${objType} >> 5) & 7u] & (1u << ((u32)${objType} & 31u))) != 0u;`;
  if (hasType == 0) return 0;
  if (Porffor.IR.loadI32(underlyingStore, 0) == 0) return 0;
  if (underlyingBuckets == 0) __Porffor_underlyingRebuild();

  let lookupHash: i32 = Porffor.IR.ptr(_obj);
  lookupHash = lookupHash >>> 3;
  lookupHash ^= lookupHash >>> 16;
  lookupHash *= 0x7feb352d;
  lookupHash ^= lookupHash >>> 15;
  lookupHash ^= objType;

  let slot: i32 = lookupHash & (underlyingBucketsCap - 1);
  while (true) {
    const entry: i32 = Porffor.IR.loadI32(underlyingBuckets + slot * 4, 0);
    if (entry == 0) return 0;

    const base: i32 = underlyingStore + 8 + (entry - 1) * 16;
    if (Porffor.fastAnd(
      Porffor.IR.ptr(Porffor.IR.loadJv(base, 0)) == Porffor.IR.ptr(_obj),
      Porffor.IR.loadU8(base, 12) == objType
    ))
      return Porffor.IR.loadI32(base, 8);

    slot = (slot + 1) & (underlyingBucketsCap - 1);
  }
};

// these types materialize own props into their underlying object, reads of other types need not create one
// The bytes of an element of a typed array that is as it was made: it has no underlying object (an own property,
// another prototype), so its BYTES_PER_ELEMENT is its type's prototype's, which no program can change
// (not writable, not configurable). 0 for anything else, read the generic way
export const __Porffor_typedArray_plainElementSize = (obj: any): i32 => {
  const t: i32 = Porffor.type(obj);
  if (Porffor.fastOr(t < Porffor.TYPES.uint8clampedarray, t > Porffor.TYPES.float64array)) return 0;
  let used: i32 = 0;
  Porffor.c`${used} = (porf_underlying_types[((u32)${t} >> 5) & 7] >> ((u32)${t} & 31)) & 1;`;
  // some array of the type has one (in birds every typed array type does): this one, then
  if (used != 0) if (__Porffor_object_underlyingPtr(obj) != 0) return 0;
  if (t <= Porffor.TYPES.int8array) return 1;
  if (t <= Porffor.TYPES.int16array) return 2;
  if (t <= Porffor.TYPES.int32array) return 4;
  if (t == Porffor.TYPES.float32array) return 4;
  return 8;
};

export const __Porffor_object_underlyingToRead = (_obj: any, t: i32): any => {
  if (Porffor.fastOr(
    t == Porffor.TYPES.function, t == Porffor.TYPES.regexp,
    t == Porffor.TYPES.string, t == Porffor.TYPES.stringobject, t == Porffor.TYPES.bytestring,
    Porffor.fastAnd(t >= Porffor.TYPES.error, t <= Porffor.TYPES.suppressederror),
    t == Porffor.TYPES.__porffor_generator, t == Porffor.TYPES.__porffor_asyncgenerator
  )) return __Porffor_object_underlying(_obj);
  return __Porffor_object_underlyingIfAny(_obj);
};

export const __Porffor_object_underlyingIfAny = (_obj: any): any => {
  const objType: i32 = Porffor.type(_obj);
  if (objType == Porffor.TYPES.object) return _obj;
  if (objType <= 0x05) return null;

  const ptr: i32 = __Porffor_object_underlyingPtr(_obj);
  if (ptr == 0) return null;
  return ptr as object;
};

export const __Porffor_object_coroutinePrototype = (gen: any, underlying: object): void => {
  const callee: any = Porffor.coroutine.callee(gen);
  if (Porffor.type(callee) != Porffor.TYPES.function) return;

  const proto: any = callee.prototype;
  if (Porffor.object.isObject(proto)) Porffor.object.setPrototype(underlying, proto);
};

// regexp lastIndex lives in the header (i32 at 8) until an underlying object holds it as a real prop (header byte 20 set)
export const __Porffor_object_regexLiKey = (_obj: any, key: any): boolean => {
  if (Porffor.IR.loadU8(_obj, 20) != 0) return false;
  if ((Porffor.type(key) | 0b10000000) != Porffor.TYPES.bytestring) return false;
  return Porffor.strcmp(key, 'lastIndex');
};

export const __Porffor_object_regexLiStore = (_obj: any, value: any): boolean => {
  if (Porffor.type(value) != Porffor.TYPES.number) return false;
  const n: number = value;
  if (n != Math.trunc(n)) return false;
  if (Porffor.fastOr(n > 2147483647, n < -2147483648)) return false;
  if (n == 0) if (1 / n < 0) return false;
  const v: i32 = n;
  Porffor.IR.storeI32(_obj, 8, v);
  return true;
};

export const __Porffor_object_underlying = (_obj: any): any => {
  const objType: i32 = Porffor.type(_obj);
  if (objType == Porffor.TYPES.object) return _obj;

  if (objType > 0x05) {
    if (objType == Porffor.TYPES.array) {
      const cached: i32 = Porffor.IR.loadI32(_obj, 12);
      if (cached != 0) return cached as object;
    }

    if (underlyingStore == 0) {
      underlyingStore = Porffor.malloc();
      Porffor.IR.storeI32(underlyingStore, 0, 0);
      Porffor.IR.storeI32(underlyingStore, 4, 1023);
    }

    let underlyingLength: i32 = Porffor.IR.loadI32(underlyingStore, 0);
    if (Porffor.fastAnd(underlyingBuckets == 0, underlyingLength > 0)) __Porffor_underlyingRebuild();

    if (underlyingBuckets != 0) {
      let lookupHash: i32 = Porffor.IR.ptr(_obj);
      lookupHash = lookupHash >>> 3;
      lookupHash ^= lookupHash >>> 16;
      lookupHash *= 0x7feb352d;
      lookupHash ^= lookupHash >>> 15;
      lookupHash ^= objType;

      let slot: i32 = lookupHash & (underlyingBucketsCap - 1);
      while (true) {
        const entry: i32 = Porffor.IR.loadI32(underlyingBuckets + slot * 4, 0);
        if (entry == 0) break;

        const base: i32 = underlyingStore + 8 + (entry - 1) * 16;
        if (Porffor.fastAnd(
          Porffor.IR.ptr(Porffor.IR.loadJv(base, 0)) == Porffor.IR.ptr(_obj),
          Porffor.IR.loadU8(base, 12) == objType
        ))
          return Porffor.IR.loadI32(base, 8) as object;

        slot = (slot + 1) & (underlyingBucketsCap - 1);
      }
    }

    // grow the weak store before allocating the underlying object: this malloc
    // could otherwise collect the not-yet-registered object
    const capacity: i32 = Porffor.IR.loadI32(underlyingStore, 4);
    if (underlyingLength >= capacity) {
      const newCapacity: i32 = capacity * 2;
      const newStore: i32 = Porffor.malloc(8 + newCapacity * 16);

      underlyingLength = Porffor.IR.loadI32(underlyingStore, 0);
      const copyBytes: i32 = 8 + underlyingLength * 16;
      for (let i: i32 = 0; i < copyBytes; i += 4) {
        Porffor.IR.storeI32(newStore + i, 0, Porffor.IR.loadI32(underlyingStore + i, 0));
      }

      // a stale conservative root to the old store must not mark its dead keys
      Porffor.IR.storeI32(underlyingStore, 0, 0);
      underlyingStore = newStore;
      Porffor.IR.storeI32(underlyingStore, 4, newCapacity);
    }

    let obj: any = _obj;
    Porffor.c`porf_underlying_mark((i32)${objType});`;

    let underlyingCapacity: i32 = 4;
    if (Porffor.fastOr(
      objType == Porffor.TYPES.string,
      objType == Porffor.TYPES.stringobject
    )) {
      underlyingCapacity = (obj as string).length + 1;
      if (underlyingCapacity > 4097) underlyingCapacity = 4;
    } else if (objType == Porffor.TYPES.bytestring) {
      underlyingCapacity = (obj as bytestring).length + 1;
      if (underlyingCapacity > 4097) underlyingCapacity = 4;
    }

    const underlying: object = __Porffor_object_new(underlyingCapacity);

    // publish before initialization can allocate, so the GC's underlying-store scanner sees both
    underlyingLength = Porffor.IR.loadI32(underlyingStore, 0);
    Porffor.IR.storeI32(underlyingStore, 0, underlyingLength + 1);
    const base: i32 = underlyingStore + 8 + underlyingLength * 16;
    Porffor.IR.storeJv(base, 0, _obj);
    Porffor.IR.storeI32(base, 8, underlying);
    Porffor.IR.storeU8(base, 12, objType);

    if (objType == Porffor.TYPES.function) {
      __Porffor_object_fastAdd(underlying, 'length', __Porffor_funcLut_length(obj), 0b0010);
      __Porffor_object_fastAdd(underlying, 'name', __Porffor_funcLut_name(obj), 0b0010);

      if (ecma262.IsConstructor(_obj)) { // constructor
        const proto: object = __Porffor_object_new(1);
        __Porffor_object_fastAdd(underlying, 'prototype', proto, 0b1000);
        __Porffor_object_fastAdd(proto, 'constructor', _obj, 0b1010);
      } else {
        if (Porffor.comptime.flag`hasType.__porffor_generator`) {
          if (__Porffor_funcLut_coroKind(_obj) == 2) {
            Porffor.object.setPrototype(underlying, __Porffor_GeneratorFunction_prototype);
            const proto: object = __Porffor_object_new(0);
            Porffor.object.setPrototype(proto, __Porffor_Generator_prototype);
            __Porffor_object_fastAdd(underlying, 'prototype', proto, 0b1000);
          }
        }
        if (Porffor.comptime.flag`hasType.__porffor_asyncgenerator`) {
          if (__Porffor_funcLut_coroKind(_obj) == 4) {
            Porffor.object.setPrototype(underlying, __Porffor_AsyncGeneratorFunction_prototype);
            const proto: object = __Porffor_object_new(0);
            Porffor.object.setPrototype(proto, __Porffor_AsyncGenerator_prototype);
            __Porffor_object_fastAdd(underlying, 'prototype', proto, 0b1000);
          }
        }
      }
    }

    if (Porffor.fastAnd(objType >= Porffor.TYPES.error, objType <= Porffor.TYPES.suppressederror)) {
      // the message slot is the own message property, if any
      const message: any = Porffor.IR.loadJv(obj, 0);
      if (message !== undefined) __Porffor_object_fastAdd(underlying, 'message', message, 0b1010);
    }

    if (Porffor.comptime.flag`hasType.__porffor_generator`) {
      if (objType == Porffor.TYPES.__porffor_generator) __Porffor_object_coroutinePrototype(obj, underlying);
    }
    if (Porffor.comptime.flag`hasType.__porffor_asyncgenerator`) {
      if (objType == Porffor.TYPES.__porffor_asyncgenerator) __Porffor_object_coroutinePrototype(obj, underlying);
    }

    if (objType == Porffor.TYPES.regexp) {
      __Porffor_object_fastAdd(underlying, 'lastIndex', Porffor.IR.loadI32(obj, 8), 0b1000);
      Porffor.IR.storeU8(obj, 20, 1);
    }

    if (objType == Porffor.TYPES.array) {
      // index props are not materialized (the live array is the source of truth), only expando props and length live here
      const len: i32 = Porffor.IR.loadI32(obj, 0);
      __Porffor_object_fastAdd(underlying, 'length', len, 0b1000);
    }

    if (Porffor.fastOr(
      objType == Porffor.TYPES.string,
      objType == Porffor.TYPES.stringobject
    )) {
      const len: i32 = (obj as string).length;
      __Porffor_object_fastAdd(underlying, 'length', len, 0b0000);

      // size/capacity are u16: skip per-index props for huge strings
      const matLen: i32 = len > 4096 ? 0 : len;
      for (let i: i32 = 0; i < matLen; i++) {
        __Porffor_object_fastAdd(underlying, Porffor.callThis(__Number_prototype_toString, i), (obj as string)[i], 0b0100);
      }

      if (objType == Porffor.TYPES.string) {
        Porffor.IR.storeU8(underlying, 4, Porffor.IR.loadU8(underlying, 4) | 0b0001);
      }
    }

    if (objType == Porffor.TYPES.bytestring) {
      const len: i32 = (obj as bytestring).length;
      __Porffor_object_fastAdd(underlying, 'length', len, 0b0000);

      const matLen: i32 = len > 4096 ? 0 : len;
      for (let i: i32 = 0; i < matLen; i++) {
        __Porffor_object_fastAdd(underlying, Porffor.callThis(__Number_prototype_toString, i), (obj as bytestring)[i], 0b0100);
      }

      Porffor.IR.storeU8(underlying, 4, Porffor.IR.loadU8(underlying, 4) | 0b0001);
    }

    if (objType == Porffor.TYPES.array) Porffor.IR.storeI32(obj, 12, Porffor.IR.ptr(underlying));
    if (Porffor.fastOr(underlyingBuckets == 0, (underlyingLength + 2) * 4 > underlyingBucketsCap * 3)) {
      __Porffor_underlyingRebuild();
    } else {
      __Porffor_underlyingInsertEntry(base, underlyingLength);
    }

    return underlying;
  }

  return _obj;
};

export const __Porffor_object_isObject = (arg: any): boolean => {
  const t: i32 = Porffor.type(arg);
  return Porffor.fastAnd(
    arg !== null,
    t > 0x05,
    t != Porffor.TYPES.string,
    t != Porffor.TYPES.bytestring
  );
};

// HasBinding of a with statement's object environment
export const __Porffor_with_has = (obj: any, key: any): boolean => {
  if (!(key in obj)) return false;
  const unscopables: any = obj[Symbol.unscopables];
  return !__Porffor_object_isObject(unscopables) || !unscopables[key];
};

// GetValue of an unresolvable reference
export const __Porffor_global_get = (key: any, hash: i32): any => {
  const entryPtr: i32 = __Porffor_object_lookup(globalThis, key, hash);
  if (Porffor.fastAnd(entryPtr != 0, (Porffor.IR.loadU16(entryPtr, 16) & 0b0001) == 0)) return __Porffor_object_readValue(entryPtr);

  if (!(key in globalThis)) throw new ReferenceError(key + ' is not defined');
  return globalThis[key];
};

export const __Porffor_object_isObjectOrNull = (arg: any): boolean => {
  const t: i32 = Porffor.type(arg);
  return Porffor.fastAnd(
    t > 0x05,
    t != Porffor.TYPES.string,
    t != Porffor.TYPES.bytestring
  );
};

export const __Porffor_object_isObjectOrSymbol = (arg: any): boolean => {
  const t: i32 = Porffor.type(arg);
  return Porffor.fastAnd(
    arg !== null,
    t > 0x04,
    t != Porffor.TYPES.string,
    t != Porffor.TYPES.bytestring
  );
};


export const __Porffor_object_preventExtensions = (obj: any): void => {
  if (Porffor.comptime.flag`hasFunc.Proxy`) {
    if (Porffor.type(obj) == Porffor.TYPES.proxy) {
      if (!__Porffor_proxy_preventExtensions(obj)) throw new TypeError('Proxy preventExtensions trap returned false');
      return;
    }
  }
  if (Porffor.type(obj) != Porffor.TYPES.object) {
    const of: any = obj;
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return;
    if (Porffor.type(of) == Porffor.TYPES.array) __Porffor_array_guard(of, 0);
  }

  Porffor.IR.storeU8(obj, 4, Porffor.IR.loadU8(obj, 4) | 0b0001);
};

export const __Porffor_object_isInextensible = (obj: any): boolean => {
  if (Porffor.comptime.flag`hasFunc.Proxy`) {
    if (Porffor.type(obj) == Porffor.TYPES.proxy) return !__Porffor_proxy_isExtensible(obj);
  }
  if (Porffor.type(obj) != Porffor.TYPES.object) {
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return false;
  }

  return (Porffor.IR.loadU8(obj, 4) & 0b0001) != 0;
};

export const __Porffor_object_setPrototype = (obj: any, proto: any): void => {
  if (Porffor.comptime.flag`hasFunc.Proxy`) {
    if (Porffor.type(obj) == Porffor.TYPES.proxy) {
      if (!__Porffor_proxy_setPrototypeOf(obj, proto)) throw new TypeError('Proxy setPrototypeOf trap returned false');
      return;
    }
  }
  if (Porffor.type(obj) != Porffor.TYPES.object) {
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return;
  }

  if (__Porffor_object_isObjectOrNull(proto)) {
    // a custom prototype for Array.prototype may have index props
    if (Porffor.IR.loadU8(obj, 4) & 0b0010) {
      if (Porffor.fastAnd(Porffor.IR.ptr(obj) != Porffor.IR.ptr(__Object_prototype), Porffor.IR.ptr(proto) != Porffor.IR.ptr(__Object_prototype))) indexKeysUsed = 1;
    }
    __Porffor_object_icInvalidate(obj);
    const old: i32 = Porffor.IR.loadU16(obj, 6);
    if (old != 0) {
      // the same keys from the new prototype's root
      let shape: i32 = __Porffor_object_shapeTransition(Porffor.type(proto) == Porffor.TYPES.object ? 2 : 3, proto, Porffor.IR.ptr(proto), 0);
      const size: i32 = Porffor.IR.loadU16(obj, 0);
      const desc: i32 = __Porffor_object_shapeDescriptors(old);
      for (let i: i32 = 0; i < size; i++) {
        if (shape == 0) break;
        const d: i32 = desc + 8 + i * 12;
        shape = __Porffor_object_shapeTransition(shape, Porffor.as(Porffor.IR.loadI32(d, 4), Porffor.IR.loadU8(d, 9)), Porffor.IR.loadI32(d, 0), Porffor.IR.loadU8(d, 8));
      }
      if (shape == 0) __Porffor_object_dictionary(obj);
        else Porffor.IR.storeU16(obj, 6, shape);
    }
    Porffor.IR.storeI32(obj, 8, proto);
    Porffor.IR.storeU8(obj, 5, Porffor.type(proto));
    Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, proto);
  }
};

// GetPrototypeFromConstructor
export const __Porffor_object_setPrototypeFromConstructor = (obj: any, newTarget: any): void => {
  const proto: any = newTarget.prototype;
  if (Porffor.object.isObject(proto)) __Porffor_object_setPrototype(obj, proto);
};

export const __Porffor_object_getPrototype = (obj: any): any => {
  if (Porffor.comptime.flag`hasFunc.Proxy`) {
    if (Porffor.type(obj) == Porffor.TYPES.proxy) return __Porffor_proxy_getPrototypeOf(obj);
  }
  if (Porffor.type(obj) != Porffor.TYPES.object) {
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) {
      return undefined;
    }
  }

  return Porffor.as(Porffor.IR.loadI32(obj, 8), Porffor.IR.loadU8(obj, 5));
};

export const __Porffor_object_getPrototypeWithHidden = (obj: any, trueType: i32): any => {
  const objectProto: any = __Porffor_object_getPrototype(obj);
  if (Porffor.type(objectProto) != Porffor.TYPES.undefined) return objectProto;

  return __Porffor_object_getHiddenPrototype(trueType);
};


export const __Porffor_object_overrideAllFlags = (obj: any, overrideOr: i32, overrideAnd: i32): void => {
  if (Porffor.type(obj) != Porffor.TYPES.object) {
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return;
  }

  __Porffor_object_dictionary(obj);
  __Porffor_object_icInvalidate(obj);
  let ptr: i32 = __Porffor_object_entriesPtr(obj);
  const size: i32 = Porffor.IR.loadU16(obj, 0);
  const endPtr: i32 = ptr + size * 20;

  for (; ptr < endPtr; ptr += 20) {
    let flags: i32 = Porffor.IR.loadU8(ptr, 16);
    flags = (flags | overrideOr) & overrideAnd;
    Porffor.IR.storeU8(ptr, 16, flags);
  }
};

export const __Porffor_object_checkAllFlags = (obj: any, dataAnd: i32, accessorAnd: i32, dataExpected: i32, accessorExpected: i32): boolean => {
  if (Porffor.type(obj) != Porffor.TYPES.object) {
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return false;
  }

  const size: i32 = Porffor.IR.loadU16(obj, 0);
  for (let i: i32 = 0; i < size; i++) {
    const flags: i32 = __Porffor_object_slotFlags(obj, i);
    if (flags & 0b0001) {
      // accessor
      if ((flags & accessorAnd) != accessorExpected) return false;
    } else {
      // data
      if ((flags & dataAnd) != dataExpected) return false;
    }

  }

  return true;
};

// keys that can intercept or block assignments up a prototype chain: accessors and non-writable data
export const __Porffor_object_markSetKey = (hash: i32): void => {
  Porffor.c`porf_accessor_keys[((u32)${hash} >> 5) & 63] |= 1u << ((u32)${hash} & 31);`;
};

export const __Porffor_object_markAllSetKeys = (obj: any): void => {
  if (Porffor.type(obj) != Porffor.TYPES.object) obj = __Porffor_object_underlying(obj);
  if (Porffor.type(obj) != Porffor.TYPES.object) return;
  const size: i32 = Porffor.IR.loadU16(obj, 0);
  for (let i: i32 = 0; i < size; i++) __Porffor_object_markSetKey(__Porffor_object_slotHash(obj, i));
};

export const __Porffor_object_slotWriteAccessor = (obj: any, i: i32, get: i32, set: i32): void => {
  __Porffor_object_icInvalidate(obj);
  const ptr: i32 = __Porffor_object_slotPtr(obj, i);
  Porffor.IR.storeI32(ptr, 0, get);
  Porffor.IR.storeI32(ptr, 4, set);
  if (Porffor.IR.loadU16(obj, 6) != 0) Porffor.IR.storeU8(__Porffor_object_typeAt(Porffor.IR.loadI32(obj, 12), i), 0, __Porffor_object_accessorType());
  __Porffor_object_markSetKey(__Porffor_object_slotHash(obj, i));
};

// a setter, read-only prop or proxy up a prototype chain is only possible for marked keys
export const __Porffor_object_mayHaveSetter = (hash: i32): boolean => {
  if (Porffor.comptime.flag`hasFunc.Proxy`) return true;
  return __Porffor_object_mayHaveAccessorKey(hash);
};

// whether any accessor was ever defined with a key of this hash, Proxy aside
export const __Porffor_object_mayHaveAccessorKey = (hash: i32): boolean => {
  let bit: i32 = 0;
  Porffor.c`${bit} = (porf_accessor_keys[((u32)${hash} >> 5) & 63] >> ((u32)${hash} & 31)) & 1;`;
  return bit != 0;
};

// the entry of a key, converting obj to a dictionary
export const __Porffor_object_lookup = (obj: any, target: any, targetHash: i32): i32 => {
  if (Porffor.IR.ptr(obj) == 0) return 0;
  __Porffor_object_dictionary(obj);
  return __Porffor_object_lookupEntry(obj, target, targetHash);
};

export const __Porffor_object_lookupEntry = (obj: any, target: any, targetHash: i32): i32 => {
  let ptr: i32 = __Porffor_object_entriesPtr(obj);
  const endPtr: i32 = ptr + Porffor.IR.loadU16(obj, 0) * 20;

  if (Porffor.comptime.flag`hasType.symbol`) {
    if (Porffor.type(target) == Porffor.TYPES.symbol) {
      // symbols are equal by pointer
      const targetPtr: i32 = Porffor.IR.ptr(target);
      for (; ptr < endPtr; ptr += 20) {
        if (Porffor.fastAnd(Porffor.IR.loadI32(ptr, 4) == targetPtr, Porffor.IR.loadU8(ptr, 18) == Porffor.TYPES.symbol)) return ptr;
      }

      return 0;
    }
  }

  if (Porffor.IR.loadU8(obj, 4) & 0b1000) {
    if (Porffor.IR.loadU8(obj, 4) & 0b100000) __Porffor_object_rebuildIndex(obj);
    const capacity: i32 = Porffor.IR.loadU16(obj, 2);
    const index: i32 = ptr + capacity * 20;
    const mask: i32 = capacity * 2 - 1;
    let slot: i32 = targetHash & mask;
    while (true) {
      const i: i32 = Porffor.IR.loadU16(__Porffor_object_indexSlot(index, slot), 0);
      if (i == 0) return 0;
      const entryPtr: i32 = ptr + (i - 1) * 20;
      if (Porffor.IR.loadI32(entryPtr, 0) == targetHash) if (__Porffor_object_entryIs(entryPtr, target)) return entryPtr;
      slot = (slot + 1) & mask;
    }
  }

  for (; ptr < endPtr; ptr += 20) {
    if (Porffor.IR.loadI32(ptr, 0) == targetHash) if (__Porffor_object_entryIs(ptr, target)) return ptr;
  }

  return 0;
};

// another key can share the hash
export const __Porffor_object_entryIs = (entryPtr: i32, target: any): boolean => {
  if (Porffor.IR.loadI32(entryPtr, 4) == Porffor.IR.ptr(target)) return true;
  return Porffor.strcmp(target, Porffor.as(Porffor.IR.loadI32(entryPtr, 4), Porffor.IR.loadU8(entryPtr, 18)));
};

export const __Porffor_array_propertyKeyIndex = (key: any): i32 => {
  const keyType: i32 = Porffor.type(key);
  if (Porffor.fastAnd(keyType != Porffor.TYPES.string, keyType != Porffor.TYPES.bytestring)) return -1;

  const len: i32 = key.length;
  if (len == 0) return -1;

  let digit: i32 = key.charCodeAt(0) - 48;
  if (Porffor.fastOr(digit < 0, digit > 9)) return -1;
  if (Porffor.fastAnd(len > 1, digit == 0)) return -1;

  let out: i32 = digit;
  for (let i: i32 = 1; i < len; i++) {
    digit = key.charCodeAt(i) - 48;
    if (Porffor.fastOr(digit < 0, digit > 9)) return -1;
    if (Porffor.fastOr(out > 214748364, Porffor.fastAnd(out == 214748364, digit > 6))) return -1;

    out = out * 10 + digit;
  }

  return out;
};

export const __Porffor_array_isLengthKey = (key: any): boolean => {
  if (Porffor.type(key) != Porffor.TYPES.bytestring) return false;
  if (Porffor.IR.loadI32(key, 0) != 6) return false;
  return Porffor.strcmp(key, 'length');
};

export const __Porffor_object_get = (_obj: any, key: any): any => {
  const trueType: i32 = Porffor.type(_obj);
  if (Porffor.fastAnd(trueType == Porffor.TYPES.object, Porffor.IR.ptr(_obj) != 0, (Porffor.type(key) | 0b10000000) == Porffor.TYPES.bytestring)) {
    const hash: i32 = __Porffor_object_hash(key);
    const slot: i32 = __Porffor_object_find(_obj, key, hash);
    if (slot != 0) return __Porffor_object_slotRead(_obj, slot - 1, _obj);
    const protoType: i32 = Porffor.IR.loadU8(_obj, 5);
    if (protoType == Porffor.TYPES.object) {
      if (Porffor.IR.loadI32(_obj, 8) == 0) return undefined;
    } else if (Porffor.fastAnd(protoType == Porffor.TYPES.undefined, hash != 212292208)) {
      const pslot: i32 = __Porffor_object_find(__Object_prototype, key, hash);
      if (pslot != 0) return __Porffor_object_slotRead(__Object_prototype, pslot - 1, _obj);
      if (Porffor.fastOr(Porffor.IR.loadU8(__Object_prototype, 5) == Porffor.TYPES.undefined, Porffor.IR.loadI32(__Object_prototype, 8) == 0)) return undefined;
    }
  }
  let obj: any = _obj;
  if (Porffor.comptime.flag`hasFunc.Proxy`) {
    if (trueType == Porffor.TYPES.proxy) return __Porffor_proxy_get(_obj, ecma262.ToPropertyKey(key), _obj);
  }
  if (trueType == Porffor.TYPES.regexp) if (__Porffor_object_regexLiKey(_obj, key)) return Porffor.IR.loadI32(_obj, 8);
  if (trueType == Porffor.TYPES.object) {
    if (Porffor.IR.ptr(obj) == 0) throw new TypeError('Cannot get property of null');
  } else {
    if (trueType == Porffor.TYPES.undefined) throw new TypeError('Cannot get property of null');
    obj = __Porffor_object_underlyingToRead(obj, trueType);
  }

  key = ecma262.ToPropertyKey(key);

  // integer-indexed exotic objects never look numeric keys up on the prototype chain
  if (Porffor.fastAnd(trueType >= Porffor.TYPES.uint8clampedarray, trueType <= Porffor.TYPES.float64array)) {
    const n: any = __Porffor_typedArray_numericKey(key);
    if (Porffor.type(n) == Porffor.TYPES.number) return __Porffor_typedArray_validIndex(_obj, n) ? _obj[n] : undefined;
  }
  if (trueType == Porffor.TYPES.array) {
    const index: i32 = __Porffor_array_propertyKeyIndex(key);
    if (index != -1) {
      if (__Porffor_array_has(_obj as any[], index)) return (_obj as any[])[index];
    } else if (__Porffor_array_isLengthKey(key)) return (_obj as any[]).length;
  }

  const hash: i32 = __Porffor_object_hash(key);
  let slot: i32 = 0;
  if (Porffor.type(obj) == Porffor.TYPES.object) if (Porffor.IR.ptr(obj) != 0) slot = __Porffor_object_find(obj, key, hash);
  if (slot == 0) {
    // check prototype chain
    if (trueType == Porffor.TYPES.object) {
      obj = __Porffor_object_getPrototype(obj);
      // if undefined, prototype is object.prototype
      if (Porffor.type(obj) == Porffor.TYPES.undefined) obj = __Object_prototype;
    } else if (obj == null) obj = __Porffor_object_getHiddenPrototype(trueType);
      else obj = __Porffor_object_getPrototypeWithHidden(obj, trueType);
    if (obj == null) return undefined;

    // todo/opt: put this behind comptime flag if only __proto__ is used
    if (hash == 212292208) if (Porffor.strcmp(key, '__proto__')) {
      // get prototype: Object.prototype's accessor, so only for what inherits from it
      // (new F().__proto__ is undefined when F.prototype = Object.create(null))
      let p: any = obj;
      while (p != null) {
        if (p == __Object_prototype) return obj;
        p = Porffor.object.getPrototypeWithHidden(p, Porffor.type(p));
      }
    }

    if (Porffor.comptime.flag`hasFunc.Proxy`) {
      if (Porffor.type(obj) == Porffor.TYPES.proxy) return __Porffor_proxy_get(obj, key, _obj);
    }
    let proto: any = obj;
    while (true) {
      if (Porffor.type(obj) != Porffor.TYPES.object) {
        // array prototypes: own dense elements and length are not in the underlying object
        if (Porffor.type(obj) == Porffor.TYPES.array) {
          const index: i32 = __Porffor_array_propertyKeyIndex(key);
          if (index != -1) {
            if (__Porffor_array_has(obj as any[], index)) return (obj as any[])[index];
          } else if (__Porffor_array_isLengthKey(key)) return (obj as any[]).length;
        }
        obj = __Porffor_object_underlying(obj);
      }
      if (obj == null) break;
      if ((slot = __Porffor_object_find(obj, key, hash)) != 0) break;

      // inline get prototype
      obj = __Porffor_object_getPrototype(obj);
      if (Porffor.type(obj) == Porffor.TYPES.undefined) {
        obj = __Porffor_object_getHiddenPrototype(Porffor.type(proto));
        if (Porffor.IR.ptr(obj) == Porffor.IR.ptr(proto)) obj = __Object_prototype;
      }
      if (Porffor.comptime.flag`hasFunc.Proxy`) {
        if (Porffor.type(obj) == Porffor.TYPES.proxy) return __Porffor_proxy_get(obj, key, _obj);
      }
      if (Porffor.IR.ptr(obj) == Porffor.IR.ptr(proto)) break;
      proto = obj;
    }

    if (slot == 0) return undefined;
  }

  return __Porffor_object_slotRead(obj, slot - 1, _obj);
};

// [[Get]] with a receiver
export const __Porffor_object_getWithReceiver = (obj: any, key: any, receiver: any): any => {
  key = ecma262.ToPropertyKey(key);
  const hash: i32 = __Porffor_object_hash(key);
  let proto: any = obj;
  while (proto != null) {
    if (Porffor.comptime.flag`hasFunc.Proxy`) {
      if (Porffor.type(proto) == Porffor.TYPES.proxy) return __Porffor_proxy_get(proto, key, receiver);
    }

    const holder: any = __Porffor_object_underlying(proto);
    const slot: i32 = __Porffor_object_find(holder, key, hash);
    if (slot != 0) {
      if ((__Porffor_object_slotFlags(holder, slot - 1) & 0b0001) == 0) break;

      const get: Function = __Porffor_object_slotGetter(holder, slot - 1);
      if (Porffor.IR.ptr(get) == 0) return undefined;
      return Porffor.callThis(get, receiver);
    }

    const next: any = __Porffor_object_getPrototypeWithHidden(proto, Porffor.type(proto));
    if (Porffor.IR.ptr(next) == Porffor.IR.ptr(proto)) break;
    proto = next;
  }

  return obj[key];
};

// per-site get caches, 20 words then the key's hash (word 20), empty words 0 (dictionaries never cache):
//  0-3: own data hits, each (shape << 16) | slot index, in word shape & 3 (the one inline code reads), else in word
//   (shape ^ shape >> 2) & 3 when another shape holds the first (literals that differ by a key get ids 2 apart)
//  4-7, 8-11, 12-15, 16-19: prototype hits [receiver shape, holder (0: absent), (holder shape << 16) | holder slot
//   index, epoch], four as a site of four layouts reading a key some of them lack needs
//   holder shape for data slots of shaped holders and accessors on the receiver's own prototype; epoch -1 for data
//   on the receiver's own prototype, -3 for an accessor there, else icEpoch
// icMega: misses shared by all sites, the same 4 words (epoch -2: own data, -4: an own accessor) then the key pointer,
// as keys can share a hash
let icMega: i32 = 0;

// a cached read's slot index + 1 in its holder (p + 4, else obj for own), -1 when absent, 0 when stale
export const __Porffor_object_icEntry = (obj: i32, p: i32, hash: i32): i32 => {
  const holder: i32 = Porffor.IR.loadI32(p, 4);
  const i: i32 = Porffor.IR.loadI32(p, 8) & 0xffff;
  const epoch: i32 = Porffor.IR.loadI32(p, 12);
  const proto: i32 = Porffor.IR.loadI32(obj, 8);
  if (epoch < 0) {
    let owner: i32 = holder;
    if (Porffor.fastOr(epoch == -2, epoch == -4)) owner = obj;
      // 0: Object.prototype, fixed by the shape
      else if (Porffor.fastAnd(holder != proto, proto != 0)) return 0;
    if (i >= Porffor.IR.loadU16(owner, 0)) return 0;
    if (__Porffor_object_slotHash(Porffor.as(owner, Porffor.TYPES.object), i) != hash) return 0;
    return i + 1;
  }

  if (epoch != icEpoch) return 0;
  // the shape fixes the prototype, which stays flagged unless its memory was reused (0: Object.prototype)
  if (Porffor.fastAnd(proto != 0, (Porffor.IR.loadU8(proto, 4) & 0b10000) == 0)) return 0;
  if (holder == 0) return -1;
  return i + 1;
};

// the own word a site caches a shape's slot in: shape & 3, unless another shape holds it and (shape ^ shape >> 2) & 3
// is free or this shape's
export const __Porffor_object_icOwnWord = (slot: i32, shape: i32): i32 => {
  const first: i32 = slot + (shape & 3) * 4;
  const held: i32 = (Porffor.IR.loadI32(first, 0) >> 16) & 0xffff;
  if (Porffor.fastOr(held == 0, held == shape)) return first;
  const second: i32 = slot + ((shape ^ (shape >> 2)) & 3) * 4;
  const secondHeld: i32 = (Porffor.IR.loadI32(second, 0) >> 16) & 0xffff;
  if (Porffor.fastOr(secondHeld == 0, secondHeld == shape)) return second;
  return first;
};

// A site's inline entry, what the code at the site reads before it calls here (codegen.js, icHit): past the 256 sites
// of its chunk, at the place the site's word 21 names in 8-byte steps (0xfff: none; 0x8000: a method's read, whose
// entry has a prototype part behind its own)
export const __Porffor_object_icFast = (slot: i32): i32 => {
  if (slot == 0) return 0;
  const place: i32 = Porffor.IR.loadU16(slot, 84) & 0xfff;
  if (place == 0xfff) return 0;
  return slot - Porffor.IR.loadU8(slot, 86) * 88 + 22528 + place * 8;
};

// the entry's own part: a shape, then where an object of that shape keeps the key's value and its type, from its
// values (valueAt and typeAt of the slot). first: only an empty entry is written (it holds -1), so the first shape a
// site meets stays until another has missed it often (see get_ic)
// A read's site has two of them (0x4000 in its word 21), the second 8 bytes on: filled after the first, and then the
// two take turns being moved
export const __Porffor_object_icFastOwn = (slot: i32, shape: i32, i: i32, first: i32): void => {
  let fast: i32 = __Porffor_object_icFast(slot);
  if (fast == 0) return;
  if ((Porffor.IR.loadU16(slot, 84) & 0x4000) != 0) {
    if (Porffor.IR.loadI32(fast, 0) != -1) {
      if (Porffor.IR.loadI32(fast, 0) == shape) return;
      if (Porffor.IR.loadI32(fast, 8) == shape) return;
      if (Porffor.IR.loadI32(fast, 8) == -1) fast += 8;
        else {
          if (first) return;
          if ((Porffor.IR.loadU8(slot, 87) & 16) != 0) fast += 8;
        }
    }
  } else if (first) if (Porffor.IR.loadI32(fast, 0) != -1) return;
  Porffor.IR.storeI32(fast, 0, shape);
  Porffor.IR.storeU16(fast, 4, 8 + i * 8 + ((i >> 3) << 3));
  Porffor.IR.storeU16(fast, 6, i + ((i >> 3) << 6));
};

// the entry's prototype part (a method's read only), for data on the receiver's own prototype, a shaped one: the
// receiver's shape, the offsets in the holder's values, the receiver's prototype word (0: Object.prototype), the
// holder, the holder's shape (at >> 16; its slot at & 0xffff)
// A read where the key may be lacking (0x4000 and 0x8000 both: codegen.js, mayLack) has the part behind its two own
// entries
export const __Porffor_object_icFastProtoAt = (slot: i32): i32 => {
  let fast: i32 = __Porffor_object_icFast(slot) + 8;
  if ((Porffor.IR.loadU16(slot, 84) & 0x4000) != 0) fast += 8;
  return fast;
};

export const __Porffor_object_icFastProto = (slot: i32, shape: i32, protoWord: i32, holder: i32, at: i32, first: i32): void => {
  if (slot == 0) return;
  if ((Porffor.IR.loadU16(slot, 84) & 0x8000) == 0) return;
  const fast: i32 = __Porffor_object_icFastProtoAt(slot);
  if (first) if (Porffor.IR.loadI32(fast, 0) != -1) return;
  const i: i32 = at & 0xffff;
  Porffor.IR.storeI32(fast, 0, shape);
  Porffor.IR.storeU16(fast, 4, 8 + i * 8 + ((i >> 3) << 3));
  Porffor.IR.storeU16(fast, 6, i + ((i >> 3) << 6));
  Porffor.IR.storeI32(fast, 8, protoWord);
  Porffor.IR.storeI32(fast, 12, holder);
  Porffor.IR.storeI32(fast, 16, (at >> 16) & 0xffff);
};

// The part for data further up the chain (a parent class's method called on a subclass's instance, a third of the
// method reads birds' sites sent to get_ic): the same three tests at the site (the receiver's shape, its prototype
// word, the holder's shape) say nothing of the prototypes between, which could gain the key. Those are flagged, so
// such a change moves the epoch, and the site is in the list icBump empties
export const __Porffor_object_icFastBound = (slot: i32, shape: i32, protoWord: i32, holder: i32, at: i32, first: i32): void => {
  if (slot == 0) return;
  const flags: i32 = Porffor.IR.loadU16(slot, 84);
  if ((flags & 0x8000) == 0) return;
  if ((flags & 0x2000) == 0) {
    if (icBound == 0) icBound = Porffor.malloc(16384 * 4);
    if (icBoundCount >= 16384) return;
    Porffor.IR.storeI32(icBound + icBoundCount * 4, 0, slot);
    icBoundCount += 1;
    Porffor.IR.storeU16(slot, 84, flags | 0x2000);
  }
  __Porffor_object_icFastProto(slot, shape, protoWord, holder, at, first);
};

// The part for a key absent from the receiver and its whole chain (`if (t.sphere)` over tiles most of which have
// none, an options object's keys nobody passed): as data in the first slot of icAbsent, which holds undefined, so
// the site's code is the same. True while the receiver keeps its shape and prototype and no flagged prototype
// changes (the epoch: icBump empties it)
export const __Porffor_object_icFastAbsent = (slot: i32, shape: i32, protoWord: i32, first: i32): void => {
  if (slot == 0) return;
  if ((Porffor.IR.loadU16(slot, 84) & 0x8000) == 0) return;
  if (icAbsent == 0) {
    icAbsent = Porffor.malloc(32);
    Porffor.IR.storeU16(icAbsent, 0, 1);
    Porffor.IR.storeU16(icAbsent, 2, 1);
    Porffor.IR.storeU16(icAbsent, 4, 0);
    Porffor.IR.storeU16(icAbsent, 6, 0xffff);
    Porffor.IR.storeI32(icAbsent, 8, 0);
    Porffor.IR.storeI32(icAbsent, 12, icAbsent + 16);
    Porffor.IR.storeI32(icAbsent, 16, 0);
    Porffor.IR.storeI32(icAbsent, 20, 0);
    Porffor.IR.storeF64(icAbsent, 24, 0);
    Porffor.IR.storeU8(icAbsent, 16, Porffor.TYPES.undefined);
  }
  __Porffor_object_icFastBound(slot, shape, protoWord, icAbsent, -65536, first);
};

// a hit here is one the site's inline entry missed: every 16th moves the entry to this shape (a site that changed its
// shape for good is followed; one that alternates between two is rewritten once in 16 reads of the rarer)
export const __Porffor_object_icFastMissed = (slot: i32): i32 => {
  const n: i32 = Porffor.IR.loadU8(slot, 87) + 1;
  Porffor.IR.storeU8(slot, 87, n);
  return (n & 15) == 0;
};

export const __Porffor_object_icGetter = (get: i32, receiver: any): any => {
  if (get == 0) return undefined;
  return Porffor.callThis(Porffor.as(get, Porffor.TYPES.function), receiver);
};

// own hits, data on the receiver's own prototype and absent keys: small enough to need no saved registers
export const __Porffor_object_get_ic = (_obj: any, key: i32, slot: i32): any => {
  if (Porffor.fastAnd(Porffor.type(_obj) == Porffor.TYPES.object, Porffor.IR.ptr(_obj) != 0)) {
    const shape: i32 = Porffor.IR.loadU16(_obj, 6);
    let own: i32 = Porffor.IR.loadI32(slot + (shape & 3) * 4, 0);
    if (((own >> 16) & 0xffff) != shape) own = Porffor.IR.loadI32(slot + ((shape ^ (shape >> 2)) & 3) * 4, 0);
    if (Porffor.fastAnd(shape != 0, ((own >> 16) & 0xffff) == shape)) {
      const values: i32 = Porffor.IR.loadI32(_obj, 12);
      const i: i32 = own & 0xffff;
      if (__Porffor_object_icFastMissed(slot)) __Porffor_object_icFastOwn(slot, shape, i, 0);
      return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
    }

    // What is not the receiver's own first (a getter, an inherited method, a constant on the prototype, an absent
    // key: Pixi's draw reads four of those from its options a call, and a geometry's buffer through two getters):
    // the site's entries for those are in its record, already in the cache, where the shared table below is a
    // hash and most often a miss, and a shape with such an entry is never in it
    let p: i32 = slot + 16;
    if (Porffor.IR.loadI32(p, 0) != shape) {
      p = slot + 32;
      if (Porffor.IR.loadI32(p, 0) != shape) {
        p = slot + 48;
        if (Porffor.IR.loadI32(p, 0) != shape) p = slot + 64;
      }
    }
    if (Porffor.fastAnd(shape != 0, Porffor.IR.loadI32(p, 0) == shape)) {
      const holder: i32 = Porffor.IR.loadI32(p, 4);
      const at: i32 = Porffor.IR.loadI32(p, 8);
      const epoch: i32 = Porffor.IR.loadI32(p, 12);
      const proto: i32 = Porffor.IR.loadI32(_obj, 8);
      if (Porffor.fastAnd(epoch == -1, at > 0xffff, Porffor.fastOr(holder == proto, proto == 0), Porffor.IR.loadU16(holder, 6) == ((at >> 16) & 0xffff))) {
        const values: i32 = Porffor.IR.loadI32(holder, 12);
        const i: i32 = at & 0xffff;
        if (__Porffor_object_icFastMissed(slot)) __Porffor_object_icFastProto(slot, shape, proto, holder, at, 0);
        return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
      }
      // absent from the whole chain while no prototype on it changed
      if (Porffor.fastAnd(holder == 0, epoch == icEpoch, Porffor.fastOr(proto == 0, (Porffor.IR.loadU8(proto, 4) & 0b10000) != 0))) {
        if (__Porffor_object_icFastMissed(slot)) __Porffor_object_icFastAbsent(slot, shape, proto, 0);
        return undefined;
      }
      // a getter on the receiver's own prototype, still of the shape that held it: the getter read now, not cached
      // (called in a function of its own, last: a call in get_ic itself would make every read through it save registers)
      if (Porffor.fastAnd(epoch == -3, Porffor.fastOr(holder == proto, proto == 0), Porffor.IR.loadU16(holder, 6) == ((at >> 16) & 0xffff)))
        return __Porffor_object_icGetter(Porffor.IR.loadI32(__Porffor_object_valueAt(Porffor.IR.loadI32(holder, 12), at & 0xffff), 0), _obj);
      // data further up the chain (a parent class's method), read here instead of through icSlow: icEntry's test (no
      // prototype changed since, the receiver's prototype still one) and the holder still of the shape it had then,
      // when the slot was data
      if (Porffor.fastAnd(holder != 0, epoch == icEpoch, at > 0xffff, Porffor.fastOr(proto == 0, (Porffor.IR.loadU8(proto, 4) & 0b10000) != 0), Porffor.IR.loadU16(holder, 6) == ((at >> 16) & 0xffff))) {
        const values: i32 = Porffor.IR.loadI32(holder, 12);
        const i: i32 = at & 0xffff;
        if (__Porffor_object_icFastMissed(slot)) __Porffor_object_icFastBound(slot, shape, proto, holder, at, 0);
        return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
      }
    } else {
      // a site seeing more shapes than its words hold (records made from one literal and a spread of another): the
      // shared cache has the key's own slot by shape, under the hash the site keeps, a data slot read here
      const hash: i32 = Porffor.IR.loadI32(slot, 80);
      if (Porffor.fastAnd(hash != 0, icMega != 0, shape != 0)) {
        const m: i32 = icMega + (__Porffor_object_hashAvalanche(hash ^ (shape << 15)) & 4095) * 20;
        // -2 is data, as the shape fixes (own accessors are -4): no look at the shape's descriptors, a cache miss at
        // a site cycling through many shapes
        if (Porffor.fastAnd(Porffor.IR.loadI32(m, 0) == shape, Porffor.IR.loadI32(m, 16) == key, Porffor.IR.loadI32(m, 12) == -2)) {
          const i: i32 = Porffor.IR.loadI32(m, 8) & 0xffff;
          const values: i32 = Porffor.IR.loadI32(_obj, 12);
          // The site learns the shape too, every 16th time: its own word and its inline entry. Without that a site whose
          // first object had another shape than all that followed (birds' perches in nearestSeat, Pixi's geometries'
          // buffers) came here for every read: the shared cache already had the later shape from other sites, so
          // nothing ever told this one (on birds most reads the sites missed were these, at sites holding one shape)
          if (__Porffor_object_icFastMissed(slot)) {
            Porffor.IR.storeI32(__Porffor_object_icOwnWord(slot, shape), 0, (shape << 16) | i);
            __Porffor_object_icFastOwn(slot, shape, i, 0);
          }
          return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
        }
        // a prototype's method, getter or data (node classes' getUpdateType over a dozen classes): the shared entry
        // tested as the site's own are, without icSlow (which would also evict this site's entries each read)
        if (Porffor.fastAnd(Porffor.IR.loadI32(m, 0) == shape, Porffor.IR.loadI32(m, 16) == key)) {
          const mepoch: i32 = Porffor.IR.loadI32(m, 12);
          const holder: i32 = Porffor.IR.loadI32(m, 4);
          const at: i32 = Porffor.IR.loadI32(m, 8);
          const proto: i32 = Porffor.IR.loadI32(_obj, 8);
          if (Porffor.fastAnd(holder != 0, at > 0xffff, Porffor.IR.loadU16(holder, 6) == ((at >> 16) & 0xffff))) {
            const hvalues: i32 = Porffor.IR.loadI32(holder, 12);
            const hi: i32 = at & 0xffff;
            if (Porffor.fastAnd(mepoch == -1, Porffor.fastOr(holder == proto, proto == 0)))
              return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(hvalues, hi), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(hvalues, hi), 0));
            if (Porffor.fastAnd(mepoch == -3, Porffor.fastOr(holder == proto, proto == 0)))
              return __Porffor_object_icGetter(Porffor.IR.loadI32(__Porffor_object_valueAt(hvalues, hi), 0), _obj);
            if (Porffor.fastAnd(mepoch == icEpoch, Porffor.fastOr(proto == 0, (Porffor.IR.loadU8(proto, 4) & 0b10000) != 0)))
              return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(hvalues, hi), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(hvalues, hi), 0));
          }
        }
      }
    }
  }

  return __Porffor_object_get_icSlow(_obj, Porffor.as(key, Porffor.TYPES.bytestring), slot);
};

// a computed read of an integer key from an object (records keyed by ids: Pixi's `_gpuData[renderer.uid]` and
// `_programDataHash[program._key]`): the site's 8 entries, each the key (its ones' complement, 0 for none) and where
// it is in a shape (shape << 16 | slot), found by the key and the shape. A shape fixes which key each of its slots
// holds and that the slot is data, so a hit needs no key string, and no address is kept that could be reused
export const __Porffor_object_get_keyed = (_obj: any, key: any, slot: i32): any => {
  if (Porffor.fastAnd(Porffor.type(_obj) == Porffor.TYPES.object, Porffor.IR.ptr(_obj) != 0)) {
    // (the braces matter: without them the string keys' else belonged to the range test, and no string got here)
    if (Porffor.type(key) == Porffor.TYPES.number) {
      if (Porffor.fastAnd(key >= 0, key <= 2147483647)) {
        const k: i32 = key;
        if (k == key) {
          const shape: i32 = Porffor.IR.loadU16(_obj, 6);
          const e: i32 = slot + ((k ^ shape) & 7) * 8;
          const own: i32 = Porffor.IR.loadI32(e, 4);
          if (Porffor.fastAnd(shape != 0, Porffor.IR.loadI32(e, 0) == ~k, ((own >> 16) & 0xffff) == shape)) {
            const values: i32 = Porffor.IR.loadI32(_obj, 12);
            const i: i32 = own & 0xffff;
            return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
          }
          if (shape != 0) return __Porffor_object_get_keyedMiss(_obj, key, k, shape, e);
        }
      }
    } else if (Porffor.fastOr(Porffor.type(key) == Porffor.TYPES.bytestring, Porffor.type(key) == Porffor.TYPES.string)) {
      // a string key by its address (see get_keyedString): the same entries, an address in place of a number's
      // complement (those have their top bit set, an address kept here never)
      const shape: i32 = Porffor.IR.loadU16(_obj, 6);
      if (shape != 0) {
        const kp: i32 = Porffor.IR.ptr(key);
        const e: i32 = slot + (((kp >> 3) ^ shape) & 7) * 8;
        const own: i32 = Porffor.IR.loadI32(e, 4);
        if (Porffor.fastAnd(Porffor.IR.loadI32(e, 0) == kp, ((own >> 16) & 0xffff) == shape)) {
          const values: i32 = Porffor.IR.loadI32(_obj, 12);
          const i: i32 = own & 0xffff;
          return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
        }
        return __Porffor_object_get_keyedString(_obj, key, kp, shape, e);
      }
      // a dictionary (a record keyed by names, `dict[name]`): its own data entry found by hash, read in place
      const kp: i32 = Porffor.IR.ptr(key), op: i32 = Porffor.IR.ptr(_obj);
      let seen: i32 = 0;
      Porffor.c`${seen} = porf_found((u32)${kp}, (u32)${op});`;
      const entryPtr: i32 = seen != 0 ? Porffor.IR.loadI32(_obj, 12) + (seen - 1) * 20 : __Porffor_object_lookupEntry(_obj, key, __Porffor_object_hash(key));
      if (entryPtr != 0) if ((Porffor.IR.loadU8(entryPtr, 16) & 0b0001) == 0) {
        if (seen == 0) if ((Porffor.IR.loadU8(entryPtr, 16) & 0b1000) != 0) __Porffor_object_noteFound(_obj, key, (entryPtr - Porffor.IR.loadI32(_obj, 12)) / 20);
        return Porffor.as(Porffor.IR.loadUnF64(entryPtr, 8), Porffor.IR.loadU8(entryPtr, 17));
      }
    }
  }
  return __Porffor_object_get(_obj, key);
};

// The site's entries missed (more shapes and keys than 8: Pixi's VAO caches, one per geometry, keyed by program; its
// uniform sync, one function reading every group's uniforms by name): a table every keyed site shares, 4096 of the
// same two words found by key and shape, before the generic find. An own data slot found that way fills both;
// anything else (absent, an accessor, the prototype's) is read the generic way.
// A global holding the heap's memory is a root only by name: keyIcMega is in render.js's list
let keyIcMega: i32 = 0;

// A computed read with a string key (`for (const name in uniforms) data[name]`, a table read by a kind's name): the
// generic read hashes the key and finds it in the shape each time. The site keeps the key's address with the shape
// and the slot instead, for an own data slot, and only for a string that is never freed, so that the address cannot
// come to hold another: the shape's own key for that slot (what for-in and Object.keys give back; shapes and their
// keys live forever), or a string in the program's static data (a literal). Any other key is read the generic way
export const __Porffor_object_get_keyedString = (_obj: any, key: any, kp: i32, shape: i32, e: i32): any => {
  // any string: where it was found since the last collection
  let seen: i32 = 0;
  const op: i32 = Porffor.IR.ptr(_obj);
  Porffor.c`${seen} = porf_found((u32)${kp}, (u32)${op});`;
  if (seen != 0) return __Porffor_object_slotValue(_obj, seen - 1);
  let m: i32 = 0;
  if (keyIcMega != 0) {
    m = keyIcMega + (__Porffor_object_hashAvalanche(kp ^ (shape << 15)) & 4095) * 8;
    const own: i32 = Porffor.IR.loadI32(m, 4);
    if (Porffor.fastAnd(Porffor.IR.loadI32(m, 0) == kp, ((own >> 16) & 0xffff) == shape)) {
      Porffor.IR.storeI32(e, 0, kp);
      Porffor.IR.storeI32(e, 4, own);
      const values: i32 = Porffor.IR.loadI32(_obj, 12);
      const i: i32 = own & 0xffff;
      return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
    }
  }
  const found: i32 = __Porffor_object_find(_obj, key, __Porffor_object_hash(key));
  if (Porffor.fastAnd(found != 0, found <= 0xffff)) {
    const i: i32 = found - 1;
    const flags: i32 = __Porffor_object_slotFlags(_obj, i);
    if ((flags & 0b1001) == 0b1000) {
      Porffor.c`porf_found_note((u32)${kp}, (u32)${op}, (u32)${i});`;
    }
    if ((flags & 0b0001) == 0) {
      if (kp > 0) {
        let kept: i32 = Porffor.IR.loadI32(__Porffor_object_shapeDescriptors(shape) + 8 + i * 12, 4) == kp;
        if (kept == 0) {
          Porffor.c`${kept} = (u32)${kp} < porf_heap_base;`;
        }
        if (kept != 0) {
          Porffor.IR.storeI32(e, 0, kp);
          Porffor.IR.storeI32(e, 4, (shape << 16) | i);
          if (keyIcMega == 0) {
            keyIcMega = Porffor.malloc(4096 * 8);
            Porffor.IR.fill(keyIcMega, 0, 4096 * 8);
            m = keyIcMega + (__Porffor_object_hashAvalanche(kp ^ (shape << 15)) & 4095) * 8;
          }
          Porffor.IR.storeI32(m, 0, kp);
          Porffor.IR.storeI32(m, 4, (shape << 16) | i);
        }
      }
      return __Porffor_object_slotValue(_obj, i);
    }
  }
  return __Porffor_object_get(_obj, key);
};

export const __Porffor_object_get_keyedMiss = (_obj: any, key: any, k: i32, shape: i32, e: i32): any => {
  let m: i32 = 0;
  if (keyIcMega != 0) {
    m = keyIcMega + (__Porffor_object_hashAvalanche(k ^ (shape << 15)) & 4095) * 8;
    const own: i32 = Porffor.IR.loadI32(m, 4);
    if (Porffor.fastAnd(Porffor.IR.loadI32(m, 0) == ~k, ((own >> 16) & 0xffff) == shape)) {
      Porffor.IR.storeI32(e, 0, ~k);
      Porffor.IR.storeI32(e, 4, own);
      const values: i32 = Porffor.IR.loadI32(_obj, 12);
      const i: i32 = own & 0xffff;
      return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
    }
  }
  const name: any = ecma262.ToPropertyKey(key);
  const found: i32 = __Porffor_object_find(_obj, name, __Porffor_object_hash(name));
  if (Porffor.fastAnd(found != 0, found <= 0xffff)) {
    const i: i32 = found - 1;
    if ((__Porffor_object_slotFlags(_obj, i) & 0b0001) == 0) {
      Porffor.IR.storeI32(e, 0, ~k);
      Porffor.IR.storeI32(e, 4, (shape << 16) | i);
      if (keyIcMega == 0) {
        keyIcMega = Porffor.malloc(4096 * 8);
        Porffor.IR.fill(keyIcMega, 0, 4096 * 8);
        m = keyIcMega + (__Porffor_object_hashAvalanche(k ^ (shape << 15)) & 4095) * 8;
      }
      Porffor.IR.storeI32(m, 0, ~k);
      Porffor.IR.storeI32(m, 4, (shape << 16) | i);
      return __Porffor_object_slotValue(_obj, i);
    }
  }
  return __Porffor_object_get(_obj, key);
};

// function props live in their underlying object, whose shape doesn't fix the prototype: their shape keys are tagged
export const __Porffor_object_get_icSlow = (_obj: any, key: any, slot: i32): any => {
  const hash: i32 = __Porffor_object_icHash(key, slot);
  let obj: i32 = 0;
  let tag: i32 = 0;
  if (Porffor.type(_obj) == Porffor.TYPES.object) obj = Porffor.IR.ptr(_obj);
    else if (Porffor.type(_obj) == Porffor.TYPES.function) {
      obj = __Porffor_object_underlyingPtr(_obj);
      tag = 0x10000;
    }

  if (obj != 0) {
    const shape: i32 = Porffor.IR.loadU16(obj, 6);
    if (shape != 0) {
      const values: i32 = Porffor.IR.loadI32(obj, 12);
      let own: i32 = Porffor.IR.loadI32(slot + (shape & 3) * 4, 0);
      if (((own >> 16) & 0xffff) != shape) own = Porffor.IR.loadI32(slot + ((shape ^ (shape >> 2)) & 3) * 4, 0);
      if (((own >> 16) & 0xffff) == shape) {
        const i: i32 = own & 0xffff;
        return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
      }

      const shapeKey: i32 = shape | tag;
      for (let p: i32 = slot + 16; p < slot + 80; p += 16) {
        if (Porffor.IR.loadI32(p, 0) != shapeKey) continue;

        // the receiver's own prototype, still of the shape holding a data value there
        const holder: i32 = Porffor.IR.loadI32(p, 4);
        const at: i32 = Porffor.IR.loadI32(p, 8);
        if (Porffor.fastAnd(Porffor.IR.loadI32(p, 12) == -1, at > 0xffff, Porffor.fastOr(holder == Porffor.IR.loadI32(obj, 8), Porffor.IR.loadI32(obj, 8) == 0))) {
          if (Porffor.IR.loadU16(holder, 6) == ((at >> 16) & 0xffff)) {
            const i: i32 = at & 0xffff;
            const values: i32 = Porffor.IR.loadI32(holder, 12);
            return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
          }
        }

        const found: i32 = __Porffor_object_icEntry(obj, p, hash);
        if (found == -1) return undefined;
        if (found != 0) return __Porffor_object_slotRead(Porffor.as(holder, Porffor.TYPES.object), found - 1, _obj);
        break;
      }

      if (icMega != 0) {
        const p: i32 = icMega + (__Porffor_object_hashAvalanche(hash ^ (shapeKey << 15)) & 4095) * 20;
        if (Porffor.fastAnd(Porffor.IR.loadI32(p, 0) == shapeKey, Porffor.IR.loadI32(p, 16) == Porffor.IR.ptr(key))) {
          const i: i32 = __Porffor_object_icEntry(obj, p, hash);
          if (i != 0) {
            // warm this site too
            const epoch: i32 = Porffor.IR.loadI32(p, 12);
            let holder: i32 = Porffor.IR.loadI32(p, 4);
            if (Porffor.fastOr(epoch == -2, epoch == -4)) {
              holder = obj;
              if ((__Porffor_object_slotFlags(Porffor.as(obj, Porffor.TYPES.object), i - 1) & 0b0001) == 0) {
                Porffor.IR.storeI32(__Porffor_object_icOwnWord(slot, shape), 0, (shape << 16) | (i - 1));
                if (tag == 0) __Porffor_object_icFastOwn(slot, shape, i - 1, 1);
              }
            } else {
              __Porffor_object_icStoreProto(slot, shapeKey, holder, Porffor.IR.loadI32(p, 8), epoch);
              if (Porffor.fastAnd(tag == 0, epoch == -1, Porffor.IR.loadI32(p, 8) > 0xffff)) __Porffor_object_icFastProto(slot, shape, Porffor.IR.loadI32(obj, 8), holder, Porffor.IR.loadI32(p, 8), 1);
            }
            if (i == -1) return undefined;
            return __Porffor_object_slotRead(Porffor.as(holder, Porffor.TYPES.object), i - 1, _obj);
          }
        }
      }

      // megamorphic sites: objects of other shapes often have the key where the cached ones do
      const size: i32 = Porffor.IR.loadU16(obj, 0);
      const desc: i32 = __Porffor_object_shapeDescriptors(shape);
      for (let n: i32 = 0; n < 4; n++) {
        const word: i32 = Porffor.IR.loadI32(slot + n * 4, 0);
        if (word == 0) continue;
        const i: i32 = word & 0xffff;
        if (i >= size) continue;
        const d: i32 = desc + 8 + i * 12;
        if (Porffor.fastAnd(Porffor.IR.loadI32(d, 0) == hash, (Porffor.IR.loadU8(d, 8) & 0b0001) == 0)) {
          // kept in the shared cache too, which get_ic reads before coming here again
          if (tag == 0) __Porffor_object_icStoreMega(shape, hash, Porffor.IR.ptr(key), 0, i, -2);
          return Porffor.as(Porffor.IR.loadF64(__Porffor_object_valueAt(values, i), 0), Porffor.IR.loadU8(__Porffor_object_typeAt(values, i), 0));
        }
      }
    }
  }

  return __Porffor_object_get_icMiss(_obj, key, hash, slot);
};

export const __Porffor_object_get_icMiss = (_obj: any, key: any, hash: i32, slot: i32): any => {
  let o: any = _obj;
  let tag: i32 = 0;
  if (Porffor.type(_obj) == Porffor.TYPES.function) {
    o = __Porffor_object_underlying(_obj);
    tag = 0x10000;
  } else if (Porffor.fastOr(Porffor.type(_obj) != Porffor.TYPES.object, Porffor.IR.ptr(_obj) == 0)) return __Porffor_object_get_withHash(_obj, key, hash);

  const shape: i32 = Porffor.IR.loadU16(o, 6);
  const shapeKey: i32 = shape | tag;
  const own: i32 = __Porffor_object_find(o, key, hash);
  if (own != 0) {
    if (shape != 0) {
      if ((__Porffor_object_slotFlags(o, own - 1) & 0b0001) == 0) {
        Porffor.IR.storeI32(__Porffor_object_icOwnWord(slot, shape), 0, (shape << 16) | (own - 1));
        if (tag == 0) __Porffor_object_icFastOwn(slot, shape, own - 1, 1);
      }
      __Porffor_object_icStoreMega(shapeKey, hash, Porffor.IR.ptr(key), 0, own - 1, (__Porffor_object_slotFlags(o, own - 1) & 0b0001) == 0 ? -2 : -4);
    }
    return __Porffor_object_slotRead(o, own - 1, _obj);
  }

  // own miss: walk the chain, flagging it, and cache where the key was found
  if (shape == 0) return __Porffor_object_get_withHash(_obj, key, hash);
  let obj: any = undefined;
  if (tag != 0) obj = __Porffor_object_getPrototypeWithHidden(_obj, Porffor.TYPES.function);
    else {
      const protoType: i32 = Porffor.IR.loadU8(_obj, 5);
      if (protoType == Porffor.TYPES.undefined) obj = __Object_prototype;
        else if (protoType == Porffor.TYPES.object) obj = Porffor.as(Porffor.IR.loadI32(_obj, 8), Porffor.TYPES.object);
    }
  if (Porffor.fastOr(Porffor.type(obj) != Porffor.TYPES.object, Porffor.IR.ptr(obj) == 0)) return __Porffor_object_get_withHash(_obj, key, hash);

  const first: any = obj;
  let lastProto: any = obj;
  while (true) {
    const found: i32 = __Porffor_object_find(obj, key, hash);
    if (found != 0) {
      let epoch: i32 = -1;
      if (Porffor.IR.ptr(obj) != Porffor.IR.ptr(first)) {
        __Porffor_object_icFlagChainTo(first, obj);
        epoch = icEpoch;
      }
      let at: i32 = found - 1;
      const holderShape: i32 = Porffor.IR.loadU16(obj, 6);
      if (holderShape != 0) {
        if ((__Porffor_object_slotFlags(obj, found - 1) & 0b0001) == 0) at |= holderShape << 16;
          // an accessor on the receiver's own prototype (a class's getter): epoch -3, which get_ic calls
          else if (epoch == -1) {
            at |= holderShape << 16;
            epoch = -3;
          }
      }
      __Porffor_object_icStoreMega(shapeKey, hash, Porffor.IR.ptr(key), Porffor.IR.ptr(obj), at, epoch);
      __Porffor_object_icStoreProto(slot, shapeKey, Porffor.IR.ptr(obj), at, epoch);
      if (Porffor.fastAnd(tag == 0, epoch == -1, at > 0xffff)) __Porffor_object_icFastProto(slot, shape, Porffor.IR.loadI32(_obj, 8), Porffor.IR.ptr(obj), at, 1);
      if (Porffor.fastAnd(tag == 0, epoch == icEpoch, at > 0xffff)) __Porffor_object_icFastBound(slot, shape, Porffor.IR.loadI32(_obj, 8), Porffor.IR.ptr(obj), at, 1);
      return __Porffor_object_slotRead(obj, found - 1, _obj);
    }

    obj = __Porffor_object_getPrototype(obj);
    if (Porffor.type(obj) == Porffor.TYPES.undefined) obj = __Object_prototype;
    if (Porffor.type(obj) != Porffor.TYPES.object) return __Porffor_object_get_withHash(_obj, key, hash);
    if (Porffor.fastOr(Porffor.IR.ptr(obj) == 0, Porffor.IR.ptr(obj) == Porffor.IR.ptr(lastProto))) {
      __Porffor_object_icFlagChainTo(first, lastProto);
      __Porffor_object_icStoreMega(shapeKey, hash, Porffor.IR.ptr(key), 0, 0, icEpoch);
      __Porffor_object_icStoreProto(slot, shapeKey, 0, 0, icEpoch);
      if (tag == 0) __Porffor_object_icFastAbsent(slot, shape, Porffor.IR.loadI32(_obj, 8), 1);
      return undefined;
    }
    lastProto = obj;
  }
};

// flags each prototype from the receiver's first up to the holder
export const __Porffor_object_icFlagChainTo = (obj: any, holder: any): void => {
  while (true) {
    __Porffor_object_icFlagProto(obj);
    if (Porffor.IR.ptr(obj) == Porffor.IR.ptr(holder)) return;
    let next: any = __Porffor_object_getPrototype(obj);
    if (Porffor.type(next) == Porffor.TYPES.undefined) next = __Object_prototype;
    if (Porffor.fastOr(Porffor.type(next) != Porffor.TYPES.object, Porffor.IR.ptr(next) == 0, Porffor.IR.ptr(next) == Porffor.IR.ptr(obj))) return;
    obj = next;
  }
};

export const __Porffor_object_icStoreMega = (shape: i32, hash: i32, keyPtr: i32, holder: i32, i: i32, epoch: i32): void => {
  if (icMega == 0) {
    icMega = Porffor.malloc(4096 * 20);
    Porffor.IR.fill(icMega, 0, 4096 * 20);
  }
  const p: i32 = icMega + (__Porffor_object_hashAvalanche(hash ^ (shape << 15)) & 4095) * 20;
  Porffor.IR.storeI32(p, 0, shape);
  Porffor.IR.storeI32(p, 4, holder);
  Porffor.IR.storeI32(p, 8, i);
  Porffor.IR.storeI32(p, 12, epoch);
  Porffor.IR.storeI32(p, 16, keyPtr);
};

// the first entry that is the receiver shape's or empty, else the last
export const __Porffor_object_icStoreProto = (slot: i32, shape: i32, holder: i32, i: i32, epoch: i32): void => {
  let p: i32 = slot + 16;
  while (p < slot + 64) {
    const held: i32 = Porffor.IR.loadI32(p, 0);
    if (Porffor.fastOr(held == shape, held == 0)) break;
    p += 16;
  }
  Porffor.IR.storeI32(p, 0, shape);
  Porffor.IR.storeI32(p, 4, holder);
  Porffor.IR.storeI32(p, 8, i);
  Porffor.IR.storeI32(p, 12, epoch);
};

export const __Porffor_object_get_withHash = (_obj: any, key: any, hash: i32): any => {
  let obj: any = _obj;
  const trueType: i32 = Porffor.type(obj);
  if (Porffor.comptime.flag`hasFunc.Proxy`) {
    if (trueType == Porffor.TYPES.proxy) return __Porffor_proxy_get(_obj, key, _obj);
  }
  if (trueType == Porffor.TYPES.object) {
    if (Porffor.IR.ptr(obj) == 0) throw new TypeError('Cannot get property of null');
  } else {
    if (trueType == Porffor.TYPES.undefined) throw new TypeError('Cannot get property of null');
    if (trueType == Porffor.TYPES.regexp) if (__Porffor_object_regexLiKey(_obj, key)) return Porffor.IR.loadI32(_obj, 8);
    if (Porffor.fastOr(trueType == Porffor.TYPES.array, Porffor.fastAnd(trueType >= Porffor.TYPES.uint8clampedarray, trueType <= Porffor.TYPES.float64array))) return __Porffor_object_get(_obj, key);
    obj = __Porffor_object_underlyingToRead(obj, trueType);
  }

  let slot: i32 = 0;
  if (Porffor.type(obj) == Porffor.TYPES.object) if (Porffor.IR.ptr(obj) != 0) slot = __Porffor_object_find(obj, key, hash);
  if (slot == 0) {
    // check prototype chain
    if (trueType == Porffor.TYPES.object) {
      obj = __Porffor_object_getPrototype(obj);
      // if undefined, prototype is object.prototype
      if (Porffor.type(obj) == Porffor.TYPES.undefined) obj = __Object_prototype;
    } else if (obj == null) obj = __Porffor_object_getHiddenPrototype(trueType);
      else obj = __Porffor_object_getPrototypeWithHidden(obj, trueType);

    if (Porffor.comptime.flag`hasFunc.Proxy`) {
      if (Porffor.type(obj) == Porffor.TYPES.proxy) return __Porffor_proxy_get(obj, key, _obj);
    }
    let proto: any = obj;
    while (true) {
      if (Porffor.type(obj) != Porffor.TYPES.object) {
        // array prototypes: own dense elements and length are not in the underlying object
        if (Porffor.type(obj) == Porffor.TYPES.array) {
          const index: i32 = __Porffor_array_propertyKeyIndex(key);
          if (index != -1) {
            if (__Porffor_array_has(obj as any[], index)) return (obj as any[])[index];
          } else if (__Porffor_array_isLengthKey(key)) return (obj as any[]).length;
        }
        obj = __Porffor_object_underlying(obj);
      }
      if (obj == null) break;
      if ((slot = __Porffor_object_find(obj, key, hash)) != 0) break;

      // inline get prototype
      obj = __Porffor_object_getPrototype(obj);
      if (Porffor.type(obj) == Porffor.TYPES.undefined) {
        obj = __Porffor_object_getHiddenPrototype(Porffor.type(proto));
        if (Porffor.IR.ptr(obj) == Porffor.IR.ptr(proto)) obj = __Object_prototype;
      }
      if (Porffor.comptime.flag`hasFunc.Proxy`) {
        if (Porffor.type(obj) == Porffor.TYPES.proxy) return __Porffor_proxy_get(obj, key, _obj);
      }
      if (Porffor.IR.ptr(obj) == Porffor.IR.ptr(proto)) break;
      proto = obj;
    }

    if (slot == 0) return undefined;
  }

  return __Porffor_object_slotRead(obj, slot - 1, _obj);
};

// arr[index] = value, where arr's own object u has no property of that index
export const __Porffor_array_storeIndex = (arr: any, u: any, index: i32, key: any, hash: i32, value: any, strict: boolean): void => {
  const asks: i32 = Porffor.IR.loadI32(arr, 8);
  if (__Porffor_array_has(arr as any[], index)) {
    // frozen
    if (asks < 0) if (asks & 0x20000000) {
      if (strict) throw new TypeError('Cannot assign to read only property of array');
      return;
    }
  } else {
    // a new index may hit setters or read-only props on the prototype chain
    if (Porffor.fastOr(indexKeysUsed != 0, Porffor.IR.loadU8(u, 5) != 0)) if (__Porffor_object_setIndexProto(arr, key, hash, value, strict)) return;

    if (__Porffor_object_isInextensible(u)) {
      if (strict) throw new TypeError('Cannot add property to inextensible object');
      return;
    }
    if (asks < 0) if (index >= (arr as any[]).length) if ((Porffor.IR.loadU8(__Porffor_array_lengthEntry(arr as any[]), 16) & 0b1000) == 0) {
      if (strict) throw new TypeError('Cannot add property past a read only length');
      return;
    }

    let far: i32 = 0;
    Porffor.c`${far} = porf_arr_far((u32)${arr}.val, (u32)${index});`;
    if (far != 0) if (Porffor.IR.loadU16(u, 0) < 60000) {
      __Porffor_object_slotWrite(u, __Porffor_object_add(u, key, hash, 0b1110), value);
      if (index >= (arr as any[]).length) __Porffor_array_setLength(arr as any[], index + 1);
      return;
    }
  }

  const at: i32 = Porffor.IR.ptr(arr);
  const entries: i32 = __Porffor_array_ensure(at, index + 1);
  if (index >= (arr as any[]).length) Porffor.IR.storeI32(at, 0, index + 1);

  const entry: i32 = entries + index * 8;
  // 1 / an object would run its valueOf
  if (Porffor.type(value) == Porffor.TYPES.number && Porffor.fastAnd(value === 0, 1 / value == Infinity)) {
    Porffor.IR.storeU64(entry, 0, -2243003720663040);
  } else {
    Porffor.IR.storeJv(entry, 0, value);
  }
  Porffor.IR.gcBarrierValue(at, Porffor.TYPES.array, value);
};

// a store the array's room can't take as it is (porf_arr_set_slow)
export const __Porffor_array_askedSet = (arr: any, i: any, value: any, strict: any): any => {
  if (strict) return __Porffor_object_setStrict(arr, i, value);
  return __Porffor_object_set(arr, i, value);
};

// from here on stores into arr ask first; how: 0x40000000 its elements are sealed, 0x20000000 frozen
export const __Porffor_array_guard = (arr: any, how: i32): void => {
  Porffor.c`porf_arr_guard((u32)${arr}.val, (u32)${how});`;
};

// a store on a number, boolean, symbol or BigInt: an inherited setter takes it, else strict code throws
export const __Porffor_object_setPrimitive = (base: any, key: any, value: any, strict: boolean): any => {
  if (Porffor.type(base) == Porffor.TYPES.undefined) throw new TypeError('Cannot set property of undefined');
  key = ecma262.ToPropertyKey(key);
  const hash: i32 = __Porffor_object_hash(key);
  if (hash == 212292208) if (Porffor.strcmp(key, '__proto__')) return value;

  if (__Porffor_object_mayHaveSetter(hash)) {
    let proto: any = __Porffor_object_getPrototypeWithHidden(base, Porffor.type(base));
    while (proto != null) {
      if (Porffor.comptime.flag`hasFunc.Proxy`) {
        if (Porffor.type(proto) == Porffor.TYPES.proxy) {
          if (__Porffor_proxy_set(proto, key, value, base)) return value;
          break;
        }
      }

      const holder: any = __Porffor_object_underlying(proto);
      const slot: i32 = __Porffor_object_find(holder, key, hash);
      if (slot != 0) {
        if (__Porffor_object_slotFlags(holder, slot - 1) & 0b0001) {
          const set: Function = __Porffor_object_slotSetter(holder, slot - 1);
          if (Porffor.IR.ptr(set) != 0) {
            Porffor.callThis(set, base, value);
            return value;
          }
        }
        break;
      }

      const next: any = __Porffor_object_getPrototypeWithHidden(proto, Porffor.type(proto));
      if (Porffor.IR.ptr(next) == Porffor.IR.ptr(proto)) break;
      proto = next;
    }
  }

  if (strict) throw new TypeError('Cannot create property on a primitive value');
  return value;
};

// the object isn't null (porf_found_note, render.js)
export const __Porffor_object_noteFound = (obj: any, key: any, i: i32): void => {
  if (i > 0xffff) return;
  const op: i32 = Porffor.IR.ptr(obj), kp: i32 = Porffor.IR.ptr(key);
  Porffor.c`porf_found_note((u32)${kp}, (u32)${op}, (u32)${i});`;
};

export const __Porffor_object_set = (_obj: any, key: any, value: any): any => {
  let obj: any = _obj;
  const trueType: i32 = Porffor.type(obj);
  if (Porffor.fastAnd(trueType == Porffor.TYPES.object, Porffor.IR.ptr(_obj) != 0, (Porffor.type(key) | 0b10000000) == Porffor.TYPES.bytestring)) {
    // where a read has just found it, as in o[k] = (o[k] ?? 0) + 1
    const op: i32 = Porffor.IR.ptr(_obj), kp: i32 = Porffor.IR.ptr(key);
    let seen: i32 = 0;
    Porffor.c`${seen} = porf_found((u32)${kp}, (u32)${op});`;
    if (seen != 0) {
      __Porffor_object_slotWrite(_obj, seen - 1, value);
      return value;
    }
  }
  if (Porffor.fastAnd(trueType >= Porffor.TYPES.uint8clampedarray, trueType <= Porffor.TYPES.float64array)) {
    key = ecma262.ToPropertyKey(key);
    const n: any = __Porffor_typedArray_numericKey(key);
    if (Porffor.type(n) == Porffor.TYPES.number) return __Porffor_typedArray_setIndex(_obj, n, value);
  }
  if (Porffor.comptime.flag`hasFunc.Proxy`) {
    if (trueType == Porffor.TYPES.proxy) {
      __Porffor_proxy_set(_obj, ecma262.ToPropertyKey(key), value, _obj);
      return value;
    }
  }
  if (trueType == Porffor.TYPES.regexp) if (__Porffor_object_regexLiKey(_obj, key)) if (__Porffor_object_regexLiStore(_obj, value)) return value;
  if (Porffor.type(obj) != Porffor.TYPES.object) {
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return __Porffor_object_setPrimitive(_obj, key, value, false);
  }

  if (Porffor.IR.ptr(obj) == 0) throw new TypeError('Cannot set property of null');

  key = ecma262.ToPropertyKey(key);
  const hash: i32 = __Porffor_object_hash(key);
  if (trueType == Porffor.TYPES.array) {
    if (__Porffor_array_isLengthKey(key)) {
      __Porffor_array_setLengthValue(_obj as any[], value, false);
      return value;
    }

    const index: i32 = __Porffor_array_propertyKeyIndex(key);
    if (Porffor.fastAnd(index != -1, __Porffor_object_find(obj, key, hash) == 0)) {
      __Porffor_array_storeIndex(_obj, obj, index, key, hash, value, false);
      return value;
    }
  }

  let slot: i32 = __Porffor_object_find(obj, key, hash);
  if (slot == 0) {
    // builtin-typed values inherit setters and getter-only accessors from their hidden prototype
    let proto: any = trueType == Porffor.TYPES.object ? __Porffor_object_getPrototype(obj) : __Porffor_object_getPrototypeWithHidden(obj, trueType);
    // undefined: the implicit Object.prototype, whose setters apply too
    if (Porffor.fastAnd(trueType == Porffor.TYPES.object, Porffor.type(proto) == Porffor.TYPES.undefined)) proto = __Object_prototype;
    if (hash == 212292208) if (Porffor.fastAnd(Porffor.strcmp(key, '__proto__'), proto !== null)) {
      // set prototype
      if (Porffor.object.isObjectOrNull(value)) __Object_setPrototypeOf(_obj, value);
      return value;
    }

    // check prototype chain for setter
    if (Porffor.fastAnd(proto != null, __Porffor_object_mayHaveSetter(hash))) {
      if (Porffor.comptime.flag`hasFunc.Proxy`) {
        if (Porffor.type(proto) == Porffor.TYPES.proxy) {
          __Porffor_proxy_set(proto, key, value, _obj);
          return value;
        }
      }
      if (Porffor.type(proto) != Porffor.TYPES.object) proto = __Porffor_object_underlying(proto);
      let lastProto: any = proto;
      while (true) {
        if ((slot = __Porffor_object_find(proto, key, hash)) != 0) break;

        proto = __Porffor_object_getPrototype(proto);
        if (Porffor.type(proto) == Porffor.TYPES.undefined) proto = __Object_prototype;
        if (Porffor.comptime.flag`hasFunc.Proxy`) {
          if (Porffor.type(proto) == Porffor.TYPES.proxy) {
            __Porffor_proxy_set(proto, key, value, _obj);
            return value;
          }
        }
        if (Porffor.type(proto) != Porffor.TYPES.object) proto = __Porffor_object_underlying(proto);
        if (Porffor.fastOr(proto == null, Porffor.IR.ptr(proto) == Porffor.IR.ptr(lastProto))) break;
        lastProto = proto;
      }

      if (slot != 0) {
        // found possible setter
        const tail: i32 = __Porffor_object_slotFlags(proto, slot - 1);
        if (tail & 0b0001) {
          // accessor descriptor
          const set: Function = __Porffor_object_slotSetter(proto, slot - 1);
          if (Porffor.IR.ptr(set) == 0) return value;

          Porffor.callThis(set, _obj, value);
          return value;
        }
        // read-only data
        if ((tail & 0b1000) == 0) return value;
      }
    }

    // add new entry
    // check if object is inextensible
    if (__Porffor_object_isInextensible(obj)) {
      return value;
    }

    slot = __Porffor_object_add(obj, key, hash, 0b1110) + 1;
  } else {
    // existing entry, modify it
    const tail: i32 = __Porffor_object_slotFlags(obj, slot - 1);

    if (tail & 0b0001) {
      // accessor descriptor
      const set: Function = __Porffor_object_slotSetter(obj, slot - 1);
      if (Porffor.IR.ptr(set) == 0) return value;

      Porffor.callThis(set, _obj, value);
      return value;
    }

    // data descriptor
    if (!(tail & 0b1000)) {
      // not writable, return now
      return value;
    }
    if (Porffor.fastAnd(trueType == Porffor.TYPES.object, (Porffor.type(key) | 0b10000000) == Porffor.TYPES.bytestring)) __Porffor_object_noteFound(obj, key, slot - 1);
  }

  __Porffor_object_slotWrite(obj, slot - 1, value);

  return value;
};

export const __Porffor_object_set_withHash = (_obj: any, key: any, value: any, hash: i32): any => {
  if (Porffor.comptime.flag`hasFunc.Proxy`) {
    if (Porffor.type(_obj) == Porffor.TYPES.proxy) {
      __Porffor_proxy_set(_obj, key, value, _obj);
      return value;
    }
  }
  let obj: any = _obj;
  const trueType: i32 = Porffor.type(obj);
  if (trueType == Porffor.TYPES.regexp) if (__Porffor_object_regexLiKey(_obj, key)) if (__Porffor_object_regexLiStore(_obj, value)) return value;
  if (Porffor.type(obj) != Porffor.TYPES.object) {
    // integer-indexed exotic objects take numeric keys without the prototype chain
    if (Porffor.fastAnd(trueType >= Porffor.TYPES.uint8clampedarray, trueType <= Porffor.TYPES.float64array)) return __Porffor_object_set(_obj, key, value);
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return __Porffor_object_setPrimitive(_obj, key, value, false);
  }

  if (Porffor.IR.ptr(obj) == 0) throw new TypeError('Cannot set property of null');

  let slot: i32 = __Porffor_object_find(obj, key, hash);
  if (slot == 0) {
    // check prototype chain for setter
    // builtin-typed values inherit setters and getter-only accessors from their hidden prototype
    let proto: any = trueType == Porffor.TYPES.object ? __Porffor_object_getPrototype(obj) : __Porffor_object_getPrototypeWithHidden(obj, trueType);
    // undefined: the implicit Object.prototype, whose setters apply too
    if (Porffor.fastAnd(trueType == Porffor.TYPES.object, Porffor.type(proto) == Porffor.TYPES.undefined)) proto = __Object_prototype;
    if (Porffor.fastAnd(proto != null, __Porffor_object_mayHaveSetter(hash))) {
      if (Porffor.comptime.flag`hasFunc.Proxy`) {
        if (Porffor.type(proto) == Porffor.TYPES.proxy) {
          __Porffor_proxy_set(proto, key, value, _obj);
          return value;
        }
      }
      if (Porffor.type(proto) != Porffor.TYPES.object) proto = __Porffor_object_underlying(proto);
      let lastProto: any = proto;
      while (true) {
        if ((slot = __Porffor_object_find(proto, key, hash)) != 0) break;

        proto = __Porffor_object_getPrototype(proto);
        if (Porffor.type(proto) == Porffor.TYPES.undefined) proto = __Object_prototype;
        if (Porffor.comptime.flag`hasFunc.Proxy`) {
          if (Porffor.type(proto) == Porffor.TYPES.proxy) {
            __Porffor_proxy_set(proto, key, value, _obj);
            return value;
          }
        }
        if (Porffor.type(proto) != Porffor.TYPES.object) proto = __Porffor_object_underlying(proto);
        if (Porffor.fastOr(proto == null, Porffor.IR.ptr(proto) == Porffor.IR.ptr(lastProto))) break;
        lastProto = proto;
      }

      if (slot != 0) {
        // found possible setter
        const tail: i32 = __Porffor_object_slotFlags(proto, slot - 1);
        if (tail & 0b0001) {
          // accessor descriptor
          const set: Function = __Porffor_object_slotSetter(proto, slot - 1);
          if (Porffor.IR.ptr(set) == 0) return value;

          Porffor.callThis(set, _obj, value);
          return value;
        }
        // read-only data
        if ((tail & 0b1000) == 0) return value;
      }
    }

    // add new entry
    // check if object is inextensible
    if (__Porffor_object_isInextensible(obj)) {
      return value;
    }

    slot = __Porffor_object_add(obj, key, hash, 0b1110) + 1;
  } else {
    // existing entry, modify it
    const tail: i32 = __Porffor_object_slotFlags(obj, slot - 1);

    if (tail & 0b0001) {
      // accessor descriptor
      const set: Function = __Porffor_object_slotSetter(obj, slot - 1);
      if (Porffor.IR.ptr(set) == 0) return value;

      Porffor.callThis(set, _obj, value);
      return value;
    }

    // data descriptor
    if (!(tail & 0b1000)) {
      // not writable, return now
      return value;
    }
  }

  __Porffor_object_slotWrite(obj, slot - 1, value);

  return value;
};

export const __Porffor_object_setIndexProto = (_obj: any, key: any, hash: i32, value: any, strict: boolean): boolean => {
  let proto: any = __Porffor_object_getPrototypeWithHidden(_obj, Porffor.type(_obj));
  for (let depth: i32 = 0; depth < 10000; depth++) {
    if (proto == null) break;
    if (Porffor.comptime.flag`hasFunc.Proxy`) {
      if (Porffor.type(proto) == Porffor.TYPES.proxy) break;
    }

    const o: any = Porffor.type(proto) == Porffor.TYPES.object ? proto : __Porffor_object_underlying(proto);
    if (Porffor.type(o) != Porffor.TYPES.object) break;
    const slot: i32 = __Porffor_object_find(o, key, hash);
    if (slot != 0) {
      const tail: i32 = __Porffor_object_slotFlags(o, slot - 1);
      if (tail & 0b0001) {
        const set: Function = __Porffor_object_slotSetter(o, slot - 1);
        if (Porffor.IR.ptr(set) != 0) {
          Porffor.callThis(set, _obj, value);
          return true;
        }
      } else if (tail & 0b1000) return false;

      if (strict) throw new TypeError('Cannot assign to read only property');
      return true;
    }

    let next: any = __Porffor_object_getPrototype(o);
    if (Porffor.type(next) == Porffor.TYPES.undefined) next = Porffor.IR.ptr(o) == Porffor.IR.ptr(__Object_prototype) ? null : __Object_prototype;
    if (next != null) if (Porffor.IR.ptr(next) == Porffor.IR.ptr(proto)) break;
    proto = next;
  }

  return false;
};

export const __Porffor_object_setStrict = (_obj: any, key: any, value: any): any => {
  const trueType: i32 = Porffor.type(_obj);
  if (Porffor.fastAnd(trueType == Porffor.TYPES.object, Porffor.IR.ptr(_obj) != 0, (Porffor.type(key) | 0b10000000) == Porffor.TYPES.bytestring)) {
    // where a read has just found it, as in o[k] = (o[k] ?? 0) + 1
    const op: i32 = Porffor.IR.ptr(_obj), kp: i32 = Porffor.IR.ptr(key);
    let seen: i32 = 0;
    Porffor.c`${seen} = porf_found((u32)${kp}, (u32)${op});`;
    if (seen != 0) {
      __Porffor_object_slotWrite(_obj, seen - 1, value);
      return value;
    }
    const hash: i32 = __Porffor_object_hash(key);
    let slot: i32 = __Porffor_object_find(_obj, key, hash);
    if (slot != 0) {
      if ((__Porffor_object_slotFlags(_obj, slot - 1) & 0b1001) == 0b1000) {
        __Porffor_object_noteFound(_obj, key, slot - 1);
        __Porffor_object_slotWrite(_obj, slot - 1, value);
        return value;
      }
    } else if (Porffor.fastAnd(hash != 212292208, !__Porffor_object_mayHaveSetter(hash), (Porffor.IR.loadU8(_obj, 4) & 0b0001) == 0)) {
      slot = __Porffor_object_add(_obj, key, hash, 0b1110);
      __Porffor_object_slotWrite(_obj, slot, value);
      return value;
    }
  }
  if (Porffor.comptime.flag`hasFunc.Proxy`) {
    if (trueType == Porffor.TYPES.proxy) {
      if (!__Porffor_proxy_set(_obj, ecma262.ToPropertyKey(key), value, _obj)) throw new TypeError('Cannot assign to read only property of proxy');
      return value;
    }
  }
  let obj: any = _obj;
  if (trueType == Porffor.TYPES.regexp) if (__Porffor_object_regexLiKey(_obj, key)) if (__Porffor_object_regexLiStore(_obj, value)) return value;
  if (Porffor.fastAnd(trueType >= Porffor.TYPES.uint8clampedarray, trueType <= Porffor.TYPES.float64array)) {
    key = ecma262.ToPropertyKey(key);
    const n: any = __Porffor_typedArray_numericKey(key);
    if (Porffor.type(n) == Porffor.TYPES.number) return __Porffor_typedArray_setIndex(_obj, n, value);
  }
  if (Porffor.type(obj) != Porffor.TYPES.object) {
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return __Porffor_object_setPrimitive(_obj, key, value, true);
  }

  if (Porffor.IR.ptr(obj) == 0) throw new TypeError('Cannot set property of null');

  key = ecma262.ToPropertyKey(key);
  const hash: i32 = __Porffor_object_hash(key);
  if (trueType == Porffor.TYPES.array) {
    if (__Porffor_array_isLengthKey(key)) {
      __Porffor_array_setLengthValue(_obj as any[], value, true);
      return value;
    }

    const index: i32 = __Porffor_array_propertyKeyIndex(key);
    if (Porffor.fastAnd(index != -1, __Porffor_object_find(obj, key, hash) == 0)) {
      __Porffor_array_storeIndex(_obj, obj, index, key, hash, value, true);
      return value;
    }
  }

  let slot: i32 = __Porffor_object_find(obj, key, hash);
  if (slot == 0) {
    // builtin-typed values inherit setters and getter-only accessors from their hidden prototype
    let proto: any = trueType == Porffor.TYPES.object ? __Porffor_object_getPrototype(obj) : __Porffor_object_getPrototypeWithHidden(obj, trueType);
    // undefined: the implicit Object.prototype, whose setters apply too
    if (Porffor.fastAnd(trueType == Porffor.TYPES.object, Porffor.type(proto) == Porffor.TYPES.undefined)) proto = __Object_prototype;
    if (hash == 212292208) if (Porffor.fastAnd(Porffor.strcmp(key, '__proto__'), proto !== null)) {
      // set prototype
      if (Porffor.object.isObjectOrNull(value)) __Object_setPrototypeOf(_obj, value);
      return value;
    }

    // check prototype chain for setter
    if (Porffor.fastAnd(proto != null, __Porffor_object_mayHaveSetter(hash))) {
      if (Porffor.comptime.flag`hasFunc.Proxy`) {
        if (Porffor.type(proto) == Porffor.TYPES.proxy) {
          __Porffor_proxy_set(proto, key, value, _obj);
          return value;
        }
      }
      if (Porffor.type(proto) != Porffor.TYPES.object) proto = __Porffor_object_underlying(proto);

      let lastProto: any = proto;
      while (true) {
        if ((slot = __Porffor_object_find(proto, key, hash)) != 0) break;

        proto = __Porffor_object_getPrototype(proto);
        if (Porffor.type(proto) == Porffor.TYPES.undefined) proto = __Object_prototype;
        if (Porffor.comptime.flag`hasFunc.Proxy`) {
          if (Porffor.type(proto) == Porffor.TYPES.proxy) {
            __Porffor_proxy_set(proto, key, value, _obj);
            return value;
          }
        }
        if (Porffor.type(proto) != Porffor.TYPES.object) proto = __Porffor_object_underlying(proto);
        if (Porffor.fastOr(proto == null, Porffor.IR.ptr(proto) == Porffor.IR.ptr(lastProto))) break;
        lastProto = proto;
      }

      if (slot != 0) {
        // found possible setter
        const tail: i32 = __Porffor_object_slotFlags(proto, slot - 1);
        if (tail & 0b0001) {
          // accessor descriptor
          const set: Function = __Porffor_object_slotSetter(proto, slot - 1);
          if (Porffor.IR.ptr(set) == 0) throw new TypeError('Cannot set property with only getter');

          Porffor.callThis(set, _obj, value);
          return value;
        }
        // read-only data
        if ((tail & 0b1000) == 0) throw new TypeError('Cannot assign to read only property');
      }
    }

    // add new entry
    // check if object is inextensible
    if (__Porffor_object_isInextensible(obj)) {
      throw new TypeError('Cannot add property to inextensible object');
    }

    slot = __Porffor_object_add(obj, key, hash, 0b1110) + 1;
  } else {
    // existing entry, modify it
    const tail: i32 = __Porffor_object_slotFlags(obj, slot - 1);

    if (tail & 0b0001) {
      // accessor descriptor
      const set: Function = __Porffor_object_slotSetter(obj, slot - 1);
      if (Porffor.IR.ptr(set) == 0) throw new TypeError('Cannot set property with only getter');

      Porffor.callThis(set, _obj, value);
      return value;
    }

    // data descriptor
    if (!(tail & 0b1000)) {
      // not writable, return now
      throw new TypeError('Cannot modify read-only property of object');
    }
  }

  __Porffor_object_slotWrite(obj, slot - 1, value);

  return value;
};

export const __Porffor_object_setStrict_withHash = (_obj: any, key: any, value: any, hash: i32): any => {
  const trueType: i32 = Porffor.type(_obj);
  if (Porffor.fastAnd(trueType == Porffor.TYPES.object, Porffor.IR.ptr(_obj) != 0)) {
    let slot: i32 = __Porffor_object_find(_obj, key, hash);
    if (slot != 0) {
      if ((__Porffor_object_slotFlags(_obj, slot - 1) & 0b1001) == 0b1000) {
        __Porffor_object_slotWrite(_obj, slot - 1, value);
        return value;
      }
    } else if (Porffor.fastAnd(!__Porffor_object_mayHaveSetter(hash), (Porffor.IR.loadU8(_obj, 4) & 0b0001) == 0)) {
      slot = __Porffor_object_add(_obj, key, hash, 0b1110);
      __Porffor_object_slotWrite(_obj, slot, value);
      return value;
    }
  }
  if (Porffor.comptime.flag`hasFunc.Proxy`) {
    if (trueType == Porffor.TYPES.proxy) {
      if (!__Porffor_proxy_set(_obj, key, value, _obj)) throw new TypeError('Cannot assign to read only property of proxy');
      return value;
    }
  }
  let obj: any = _obj;
  if (trueType == Porffor.TYPES.regexp) if (__Porffor_object_regexLiKey(_obj, key)) if (__Porffor_object_regexLiStore(_obj, value)) return value;
  if (Porffor.type(obj) != Porffor.TYPES.object) {
    // integer-indexed exotic objects take numeric keys without the prototype chain
    if (Porffor.fastAnd(trueType >= Porffor.TYPES.uint8clampedarray, trueType <= Porffor.TYPES.float64array)) return __Porffor_object_setStrict(_obj, key, value);
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return __Porffor_object_setPrimitive(_obj, key, value, true);
  }

  if (Porffor.IR.ptr(obj) == 0) throw new TypeError('Cannot set property of null');

  let slot: i32 = __Porffor_object_find(obj, key, hash);
  if (slot == 0) {
    // check prototype chain for setter
    // builtin-typed values inherit setters and getter-only accessors from their hidden prototype
    let proto: any = trueType == Porffor.TYPES.object ? __Porffor_object_getPrototype(obj) : __Porffor_object_getPrototypeWithHidden(obj, trueType);
    // undefined: the implicit Object.prototype, whose setters apply too
    if (Porffor.fastAnd(trueType == Porffor.TYPES.object, Porffor.type(proto) == Porffor.TYPES.undefined)) proto = __Object_prototype;
    if (Porffor.fastAnd(proto != null, __Porffor_object_mayHaveSetter(hash))) {
      if (Porffor.comptime.flag`hasFunc.Proxy`) {
        if (Porffor.type(proto) == Porffor.TYPES.proxy) {
          __Porffor_proxy_set(proto, key, value, _obj);
          return value;
        }
      }
      if (Porffor.type(proto) != Porffor.TYPES.object) proto = __Porffor_object_underlying(proto);

      let lastProto: any = proto;
      while (true) {
        if ((slot = __Porffor_object_find(proto, key, hash)) != 0) break;

        proto = __Porffor_object_getPrototype(proto);
        if (Porffor.type(proto) == Porffor.TYPES.undefined) proto = __Object_prototype;
        if (Porffor.comptime.flag`hasFunc.Proxy`) {
          if (Porffor.type(proto) == Porffor.TYPES.proxy) {
            __Porffor_proxy_set(proto, key, value, _obj);
            return value;
          }
        }
        if (Porffor.type(proto) != Porffor.TYPES.object) proto = __Porffor_object_underlying(proto);
        if (Porffor.fastOr(proto == null, Porffor.IR.ptr(proto) == Porffor.IR.ptr(lastProto))) break;
        lastProto = proto;
      }

      if (slot != 0) {
        // found possible setter
        const tail: i32 = __Porffor_object_slotFlags(proto, slot - 1);
        if (tail & 0b0001) {
          // accessor descriptor
          const set: Function = __Porffor_object_slotSetter(proto, slot - 1);
          if (Porffor.IR.ptr(set) == 0) throw new TypeError('Cannot set property with only getter');

          Porffor.callThis(set, _obj, value);
          return value;
        }
        // read-only data
        if ((tail & 0b1000) == 0) throw new TypeError('Cannot assign to read only property');
      }
    }

    // add new entry
    // check if object is inextensible
    if (__Porffor_object_isInextensible(obj)) {
      throw new TypeError('Cannot add property to inextensible object');
    }

    slot = __Porffor_object_add(obj, key, hash, 0b1110) + 1;
  } else {
    // existing entry, modify it
    const tail: i32 = __Porffor_object_slotFlags(obj, slot - 1);

    if (tail & 0b0001) {
      // accessor descriptor
      const set: Function = __Porffor_object_slotSetter(obj, slot - 1);
      if (Porffor.IR.ptr(set) == 0) throw new TypeError('Cannot set property with only getter');

      Porffor.callThis(set, _obj, value);
      return value;
    }

    // data descriptor
    if (!(tail & 0b1000)) {
      // not writable, return now
      throw new TypeError('Cannot modify read-only property of object');
    }
  }

  __Porffor_object_slotWrite(obj, slot - 1, value);

  return value;
};

// OrdinarySet with a receiver
export const __Porffor_object_setWithReceiver = (obj: any, key: any, value: any, receiver: any): boolean => {
  key = ecma262.ToPropertyKey(key);
  const hash: i32 = __Porffor_object_hash(key);
  let proto: any = obj;
  while (proto != null) {
    if (Porffor.comptime.flag`hasFunc.Proxy`) {
      if (Porffor.type(proto) == Porffor.TYPES.proxy) return __Porffor_proxy_set(proto, key, value, receiver);
    }

    const holder: any = __Porffor_object_underlying(proto);
    const slot: i32 = __Porffor_object_find(holder, key, hash);
    if (slot != 0) {
      const tail: i32 = __Porffor_object_slotFlags(holder, slot - 1);
      if ((tail & 0b0001) == 0) {
        if ((tail & 0b1000) == 0) return false;
        break;
      }

      const set: Function = __Porffor_object_slotSetter(holder, slot - 1);
      if (Porffor.IR.ptr(set) == 0) return false;
      Porffor.callThis(set, receiver, value);
      return true;
    }

    const next: any = __Porffor_object_getPrototypeWithHidden(proto, Porffor.type(proto));
    if (Porffor.IR.ptr(next) == Porffor.IR.ptr(proto)) break;
    proto = next;
  }

  if (!Porffor.object.isObject(receiver)) return false;
  const existing: any = __Reflect_getOwnPropertyDescriptor(receiver, key);
  if (existing !== undefined) {
    if (existing.writable !== true) return false;
    return __Reflect_defineProperty(receiver, key, { value });
  }

  return __Reflect_defineProperty(receiver, key, { value, writable: true, enumerable: true, configurable: true });
};

// The setter a store reached, for set_ic: on the receiver's own prototype (epoch -3: held while that prototype keeps
// its shape) or further up (the chain flagged: held while no flagged prototype changes, icEpoch). Only setters of
// shaped holders, whose shape fixes that the slot is an accessor
export const __Porffor_object_icStoreSetter = (_obj: any, key: any, hash: i32, slot: i32, shape: i32): void => {
  if (Porffor.IR.loadU8(_obj, 5) != Porffor.TYPES.object) return;
  const first: any = Porffor.as(Porffor.IR.loadI32(_obj, 8), Porffor.TYPES.object);
  if (Porffor.IR.ptr(first) == 0) return;
  let obj: any = first;
  let last: any = first;
  while (true) {
    const found: i32 = __Porffor_object_find(obj, key, hash);
    if (found != 0) {
      const holderShape: i32 = Porffor.IR.loadU16(obj, 6);
      if (holderShape == 0) return;
      if ((__Porffor_object_slotFlags(obj, found - 1) & 0b0001) == 0) return;
      let epoch: i32 = -3;
      if (Porffor.IR.ptr(obj) != Porffor.IR.ptr(first)) {
        __Porffor_object_icFlagChainTo(first, obj);
        epoch = icEpoch;
      }
      let p: i32 = slot + 40;
      if (Porffor.fastAnd(Porffor.IR.loadI32(p, 0) != shape, Porffor.IR.loadI32(p, 0) != 0)) p = slot + 56;
      Porffor.IR.storeI32(p, 0, shape);
      Porffor.IR.storeI32(p, 4, Porffor.IR.ptr(obj));
      Porffor.IR.storeI32(p, 8, (holderShape << 16) | (found - 1));
      Porffor.IR.storeI32(p, 12, epoch);
      return;
    }
    obj = __Porffor_object_getPrototype(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return;
    if (Porffor.fastOr(Porffor.IR.ptr(obj) == 0, Porffor.IR.ptr(obj) == Porffor.IR.ptr(last))) return;
    last = obj;
  }
};

// (called in a function of its own, last, as icGetter is)
export const __Porffor_object_icSetter = (set: i32, receiver: any, value: any): any => {
  Porffor.callThis(Porffor.as(set, Porffor.TYPES.function), receiver, value);
  return value;
};

// per-site set caches, 18 words, empty words 0:
//  0-3: own writable data hits, in the words reads use, each (shape << 16) | slot index
//  4-6, 7-9: appends [from shape, to shape, epoch], held while the prototype chain stays flagged
//  10-13, 14-17: setters [receiver shape, holder, (holder shape << 16) | holder slot index, epoch] (icStoreSetter):
//   a store to an accessor went the whole generic way every time (Pixi's visible, x and alpha are setters, and so
//   is each field of @pixi/3d's material data)
export const __Porffor_object_set_ic = (_obj: any, key: i32, value: any, slot: i32, strict: i32): any => {
  if (Porffor.type(_obj) == Porffor.TYPES.object) {
    if (Porffor.IR.ptr(_obj) != 0) {
      const shape: i32 = Porffor.IR.loadU16(_obj, 6);
      if (shape != 0) {
        const values: i32 = Porffor.IR.loadI32(_obj, 12);
        let own: i32 = Porffor.IR.loadI32(slot + (shape & 3) * 4, 0);
        if (((own >> 16) & 0xffff) != shape) own = Porffor.IR.loadI32(slot + ((shape ^ (shape >> 2)) & 3) * 4, 0);
        if (((own >> 16) & 0xffff) == shape) {
          const i: i32 = own & 0xffff;
          if (__Porffor_object_icFastMissed(slot)) __Porffor_object_icFastOwn(slot, shape, i, 0);
          Porffor.IR.storeF64(__Porffor_object_valueAt(values, i), 0, value);
          Porffor.IR.storeU8(__Porffor_object_typeAt(values, i), 0, Porffor.type(value));
          Porffor.IR.gcBarrierValue(_obj, Porffor.TYPES.object, value);
          return value;
        }

        for (let p: i32 = slot + 16; p < slot + 40; p += 12) {
          if (Porffor.fastOr(Porffor.IR.loadI32(p, 0) != shape, Porffor.IR.loadI32(p, 8) != icEpoch)) continue;
          const proto: i32 = Porffor.IR.loadI32(_obj, 8);
          const size: i32 = Porffor.IR.loadU16(_obj, 0);
          if (Porffor.fastAnd(
            Porffor.IR.loadU8(_obj, 4) == 0, size < Porffor.IR.loadU16(_obj, 2),
            Porffor.fastOr(proto == 0, (Porffor.IR.loadU8(proto, 4) & 0b10000) != 0)
          )) {
            Porffor.IR.storeF64(__Porffor_object_valueAt(values, size), 0, value);
            Porffor.IR.storeU8(__Porffor_object_typeAt(values, size), 0, Porffor.type(value));
            Porffor.IR.storeU16(_obj, 0, size + 1);
            Porffor.IR.storeU16(_obj, 6, Porffor.IR.loadI32(p, 4));
            Porffor.IR.gcBarrierValue(_obj, Porffor.TYPES.object, value);
            return value;
          }
          break;
        }

        let q: i32 = slot + 40;
        if (Porffor.IR.loadI32(q, 0) != shape) q = slot + 56;
        if (Porffor.IR.loadI32(q, 0) == shape) {
          const holder: i32 = Porffor.IR.loadI32(q, 4);
          const at: i32 = Porffor.IR.loadI32(q, 8);
          const epoch: i32 = Porffor.IR.loadI32(q, 12);
          const proto: i32 = Porffor.IR.loadI32(_obj, 8);
          if (Porffor.fastAnd(Porffor.IR.loadU16(holder, 6) == ((at >> 16) & 0xffff), proto != 0, Porffor.fastOr(
            Porffor.fastAnd(epoch == -3, holder == proto),
            Porffor.fastAnd(epoch == icEpoch, (Porffor.IR.loadU8(proto, 4) & 0b10000) != 0)
          ))) {
            const set: i32 = Porffor.IR.loadI32(__Porffor_object_valueAt(Porffor.IR.loadI32(holder, 12), at & 0xffff), 4);
            if (set != 0) return __Porffor_object_icSetter(set, _obj, value);
          }
        }
      }
    }
  }

  const k: any = Porffor.as(key, Porffor.TYPES.bytestring);
  return __Porffor_object_set_icMiss(_obj, k, value, __Porffor_object_icHash(k, slot), slot, strict);
};

// A constructor's run of field adds as one step: what adding keys to an object like _obj does, learnt before they are
// stored. table: four entries [flags (none), prototype's type and shape it begins with, epoch, shape and size after,
// where the first value and type go], picked by the shape, then the tries in an epoch, and that epoch. In one group of
// eight slots only, and only when no prototype has any of the keys
export const __Porffor_object_addsLearn = (_obj: any, keys: any[], table: i32): void => {
  if (Porffor.type(_obj) != Porffor.TYPES.object) return;
  if (Porffor.IR.ptr(_obj) == 0) return;
  if (Porffor.IR.loadI32(table, 68) != icEpoch) {
    Porffor.IR.storeI32(table, 68, icEpoch);
    Porffor.IR.storeI32(table, 64, 0);
  }
  Porffor.IR.storeI32(table, 64, Porffor.IR.loadI32(table, 64) + 1);

  const n: i32 = keys.length;
  const size: i32 = Porffor.IR.loadU16(_obj, 0);
  let shape: i32 = Porffor.IR.loadU16(_obj, 6);
  // the types are stored four at a time
  let room: i32 = 2;
  if (n > 2) room = 4;
  if (n > 4) room = 8;
  if (Porffor.fastOr(shape == 0, Porffor.IR.loadU8(_obj, 4) != 0, (size & 7) + room > 8, size > 200)) return;

  for (let i: i32 = 0; i < n; i++) {
    const key: any = keys[i];
    const hash: i32 = __Porffor_object_hash(key);
    if (__Porffor_object_shapeFind(shape, hash) != 0) return;
    if (__Porffor_object_chainHasKey(_obj, key, hash)) return;
    shape = __Porffor_object_shapeTransition(shape, key, hash, 0b1110);
    if (shape == 0) return;
  }
  if (!__Porffor_object_icFlagChain(_obj)) return;

  const head: i32 = Porffor.IR.loadI32(_obj, 4);
  const group: i32 = size & ~7;
  const e: i32 = table + ((head >> 12) & 48);
  Porffor.IR.storeI32(e, 0, head);
  Porffor.IR.storeI32(e, 4, icEpoch);
  Porffor.IR.storeU16(e, 8, shape);
  Porffor.IR.storeU16(e, 10, size + n);
  Porffor.IR.storeU16(e, 12, 8 + size * 8 + group);
  Porffor.IR.storeU16(e, 14, size + group * 8);
};

// Where the prototype of _obj has the methods a run of numbers has taken in (codegen.js, runMethods). entry: _obj's
// shape (-1 for none), its prototype, that one's shape, how often it was another, how many methods (all i32), and from
// 20 on for each its hash and where its value and its type are on the prototype (u16s)
export const __Porffor_object_methodsLearn = (_obj: any, entry: i32): void => {
  if (Porffor.type(_obj) != Porffor.TYPES.object) return;
  if (Porffor.IR.ptr(_obj) == 0) return;
  const shape: i32 = Porffor.IR.loadU16(_obj, 6);
  if (shape == 0) return;
  if (Porffor.IR.loadU8(_obj, 5) != Porffor.TYPES.object) return;
  const holder: i32 = Porffor.IR.loadI32(_obj, 8);
  if (holder == 0) return;
  const holderShape: i32 = Porffor.IR.loadU16(holder, 6);
  if (holderShape == 0) return;

  const n: i32 = Porffor.IR.loadI32(entry, 16);
  for (let k: i32 = 0; k < n; k++) {
    const hash: i32 = Porffor.IR.loadI32(entry + 20 + k * 8, 0);
    if (__Porffor_object_shapeFind(shape, hash) != 0) return;
    const i: i32 = __Porffor_object_shapeFind(holderShape, hash) - 1;
    if (i < 0) return;
    if ((__Porffor_object_slotFlags(Porffor.as(holder, Porffor.TYPES.object), i) & 0b0001) != 0) return;
  }

  for (let k: i32 = 0; k < n; k++) {
    const i: i32 = __Porffor_object_shapeFind(holderShape, Porffor.IR.loadI32(entry + 20 + k * 8, 0)) - 1;
    Porffor.IR.storeU16(entry + 20 + k * 8, 4, 8 + i * 8 + ((i >> 3) << 3));
    Porffor.IR.storeU16(entry + 20 + k * 8, 6, i + ((i >> 3) << 6));
  }
  Porffor.IR.storeI32(entry, 0, shape);
  Porffor.IR.storeI32(entry, 4, holder);
  Porffor.IR.storeI32(entry, 8, holderShape);
};

// Where an object of _obj's shape has the fields a run of numbers uses (codegen.js, genNumberRun). entry: that shape (-1
// for none), where the two words are that hold their types (u16s, from the object's values), a mask and what is to be
// under it for each, how often another shape came by, how many fields (u8) and words asked (u8, 3: two and
// the rest one by one), whether there is such a rest (u8), and from 48 on for each field its hash,
// where its value and its type are (u16s, 0 for one that may be missing and is), the type it must have (0: any), whether the
// run stores it, whether it may be missing and the only place that will do (from 1, 0: any)
export const __Porffor_object_fieldsLearn = (_obj: any, entry: i32): void => {
  if (Porffor.type(_obj) != Porffor.TYPES.object) return;
  if (Porffor.IR.ptr(_obj) == 0) return;
  const shape: i32 = Porffor.IR.loadU16(_obj, 6);
  if (shape == 0) return;

  // a shape that will not do leaves the one there
  const n: i32 = Porffor.IR.loadU8(entry, 44);
  let first: i32 = -1;
  let second: i32 = -1;
  let each: i32 = 0;
  for (let k: i32 = 0; k < n; k++) {
    const field: i32 = entry + 48 + k * 12;
    const i: i32 = __Porffor_object_shapeFind(shape, Porffor.IR.loadI32(field, 0)) - 1;
    // (one that may be missing has no place then)
    const optional: i32 = Porffor.IR.loadU8(field, 10);
    // the code has its place as a constant: this one, counted from 1
    const placed: i32 = Porffor.IR.loadU8(field, 11);
    if (placed != 0) if (i != placed - 1) return;
    if (i < 0) {
      if (optional == 0) return;
      continue;
    }
    const flags: i32 = __Porffor_object_slotFlags(_obj, i);
    let usable: i32 = 1;
    if ((flags & 0b0001) != 0) usable = 0;
    if (Porffor.IR.loadU8(field, 9) != 0) if ((flags & 0b1000) == 0) usable = 0;
    if (usable == 0) {
      if (optional == 0) return;
      continue;
    }

    // (one that may be of any type is in neither word)
    if (Porffor.IR.loadU8(field, 8) != 0) {
      const group: i32 = i >> 3;
      if (first == -1) first = group;
      if (group != first) {
        if (Porffor.IR.loadU8(entry, 45) == 1) return;
        if (second == -1) second = group;
        if (group != second) {
          if (Porffor.IR.loadU8(entry, 45) != 3) return;
          each = 1;
        }
      }
    }
  }
  if (Porffor.IR.loadU8(entry, 47) != 0) {
    Porffor.IR.storeI32(entry, 0, shape);
    return;
  }
  // (one of which only methods are asked)
  if (first == -1) first = 0;
  if (second == -1) second = first;

  for (let i: i32 = 8; i < 40; i += 8) Porffor.IR.storeI64(entry + i, 0, 0);
  for (let k: i32 = 0; k < n; k++) {
    const field: i32 = entry + 48 + k * 12;
    const i: i32 = __Porffor_object_shapeFind(shape, Porffor.IR.loadI32(field, 0)) - 1;
    if (Porffor.IR.loadU8(field, 10) != 0) {
      let usable: i32 = 0;
      if (i >= 0) {
        const flags: i32 = __Porffor_object_slotFlags(_obj, i);
        if ((flags & 0b0001) == 0) if (Porffor.IR.loadU8(field, 9) == 0 || (flags & 0b1000) != 0) usable = 1;
      }
      if (usable == 0) {
        Porffor.IR.storeU16(field, 4, 0);
        continue;
      }
    }
    const group: i32 = i >> 3;
    Porffor.IR.storeU16(field, 4, 8 + i * 8 + group * 8);
    Porffor.IR.storeU16(field, 6, i + group * 64);
    const type: i32 = Porffor.IR.loadU8(field, 8);
    if (type != 0) if (group == first || group == second) {
      let word: i32 = 8;
      if (group != first) word = 24;
      Porffor.IR.storeU8(entry + word + (i & 7), 0, 255);
      Porffor.IR.storeU8(entry + word + 8 + (i & 7), 0, type);
    }
  }
  Porffor.IR.storeU16(entry, 4, first * 72);
  Porffor.IR.storeU16(entry, 6, second * 72);
  Porffor.IR.storeU8(entry, 46, each);
  Porffor.IR.storeI32(entry, 0, shape);
};

// a fast way (codegen.js) met an object of another shape than the one it knows: learnt at the first miss, the second, the
// fourth, the eighth, so that the shape most often there stays longest. Where the code has the places as constants
// (entry + 47), every shape that has the fields there will do: four are kept from 8 on, u16s (porf_way_has)
export const __Porffor_object_wayMiss = (_obj: any, entry: i32): void => {
  const missed: i32 = Porffor.IR.loadI32(entry, 40) + 1;
  Porffor.IR.storeI32(entry, 40, missed);
  if ((missed & (missed - 1)) != 0) return;
  if (Porffor.type(_obj) != Porffor.TYPES.object) return;
  if (Porffor.IR.ptr(_obj) == 0) return;
  const shape: i32 = Porffor.IR.loadU16(_obj, 6);
  __Porffor_object_fieldsLearn(_obj, entry);
  if (Porffor.fastAnd(shape != 0, Porffor.IR.loadI32(entry, 0) == shape, Porffor.IR.loadU8(entry, 47) != 0)) {
    // (does not count as one that will not do)
    Porffor.IR.storeI32(entry, 40, missed - 1);
    const next: i32 = Porffor.IR.loadU8(entry, 46);
    Porffor.IR.storeU16(entry + 8 + next * 2, 0, shape);
    Porffor.IR.storeU8(entry, 46, (next + 1) & 3);
  }
};

export const __Porffor_object_wayMethodMiss = (_obj: any, entry: i32): void => {
  const missed: i32 = Porffor.IR.loadI32(entry, 12) + 1;
  Porffor.IR.storeI32(entry, 12, missed);
  if ((missed & (missed - 1)) == 0) __Porffor_object_methodsLearn(_obj, entry);
};

// site's key hash, cached past its entries (0: not yet)
export const __Porffor_object_icHash = (key: any, slot: i32): i32 => {
  let hash: i32 = Porffor.IR.loadI32(slot, 80);
  if (hash == 0) {
    hash = __Porffor_object_hash(key);
    Porffor.IR.storeI32(slot, 80, hash);
  }
  return hash;
};

export const __Porffor_object_set_icMiss = (_obj: any, key: any, value: any, hash: i32, slot: i32, strict: i32): any => {
  let shape: i32 = 0;
  let size: i32 = 0;
  if (Porffor.type(_obj) == Porffor.TYPES.object) if (Porffor.IR.ptr(_obj) != 0) {
    shape = Porffor.IR.loadU16(_obj, 6);
    size = Porffor.IR.loadU16(_obj, 0);
  }

  let out: any;
  if (strict) out = __Porffor_object_setStrict_withHash(_obj, key, value, hash);
    else out = __Porffor_object_set_withHash(_obj, key, value, hash);

  if (shape != 0) {
    const after: i32 = Porffor.IR.loadU16(_obj, 6);
    if (after != 0) {
      const found: i32 = __Porffor_object_find(_obj, key, hash);
      if (found == size + 1) {
        // appended without a setter: cache the transition while the chain stays flagged
        // the chain walked only for a key some accessor might have: most keys none ever did
        if (__Porffor_object_icFlagChain(_obj) && (!__Porffor_object_mayHaveAccessorKey(hash) || !__Porffor_object_chainHasKey(_obj, key, hash))) {
          let p: i32 = slot + 16;
          if (Porffor.fastAnd(Porffor.IR.loadI32(p, 0) != shape, Porffor.IR.loadI32(p, 0) != 0)) p = slot + 28;
          Porffor.IR.storeI32(p, 0, shape);
          Porffor.IR.storeI32(p, 4, after);
          Porffor.IR.storeI32(p, 8, icEpoch);
        }
      } else if (found != 0) {
        if ((__Porffor_object_slotFlags(_obj, found - 1) & 0b1001) == 0b1000) {
          Porffor.IR.storeI32(__Porffor_object_icOwnWord(slot, after), 0, (after << 16) | (found - 1));
          __Porffor_object_icFastOwn(slot, after, found - 1, 1);
        }
      } else if (after == shape) {
        // not the receiver's own after the store: a setter up its chain took it, or nothing did
        __Porffor_object_icStoreSetter(_obj, key, hash, slot, shape);
      }
    }
  }

  return out;
};

// Object.defineProperty(obj, 'key', { value, … }), its descriptor a literal: how is its flags, and << 4 those it gave.
// The site keeps [from shape, to shape, epoch] of a key added there, for the next object of that shape: no descriptor
// made (one inherits from Object.prototype, where a change moves icEpoch)
export const __Porffor_object_defineAt = (obj: any, key: i32, value: any, how: i32, slot: i32): void => {
  let from: i32 = 0;
  let size: i32 = 0;
  if (Porffor.type(obj) == Porffor.TYPES.object) if (Porffor.IR.ptr(obj) != 0) {
    from = Porffor.IR.loadU16(obj, 6);
    size = Porffor.IR.loadU16(obj, 0);
    if (from != 0) if (Porffor.fastAnd(
      Porffor.IR.loadI32(slot, 0) == from, Porffor.IR.loadI32(slot, 8) == icEpoch,
      Porffor.IR.loadU8(obj, 4) == 0, size < Porffor.IR.loadU16(obj, 2)
    )) {
      const values: i32 = Porffor.IR.loadI32(obj, 12);
      Porffor.IR.storeF64(__Porffor_object_valueAt(values, size), 0, value);
      Porffor.IR.storeU8(__Porffor_object_typeAt(values, size), 0, Porffor.type(value));
      Porffor.IR.storeU16(obj, 0, size + 1);
      Porffor.IR.storeU16(obj, 6, Porffor.IR.loadI32(slot, 4));
      Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, value);
      return;
    }
  }

  const desc: object = {};
  desc.value = value;
  if (how & 0b00100000) desc.configurable = (how & 0b0010) != 0;
  if (how & 0b01000000) desc.enumerable = (how & 0b0100) != 0;
  if (how & 0b10000000) desc.writable = (how & 0b1000) != 0;
  __Object_defineProperty(obj, Porffor.as(key, Porffor.TYPES.bytestring), desc);

  if (from != 0) {
    const after: i32 = Porffor.IR.loadU16(obj, 6);
    if (Porffor.fastAnd(after != 0, after != from, Porffor.IR.loadU16(obj, 0) == size + 1)) if (__Porffor_object_icFlagChain(desc)) {
      Porffor.IR.storeI32(slot, 0, from);
      Porffor.IR.storeI32(slot, 4, after);
      Porffor.IR.storeI32(slot, 8, icEpoch);
    }
  }
};

export const __Porffor_object_define = (obj: any, key: any, value: any, flags: i32): void => {
  if (Porffor.type(obj) != Porffor.TYPES.object) {
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return;
  }

  const hash: i32 = __Porffor_object_hash(key);
  let slot: i32 = __Porffor_object_find(obj, key, hash);
  if (slot == 0) {
    // add new entry
    // check if object is inextensible
    if (__Porffor_object_isInextensible(obj)) {
      throw new TypeError('Cannot define property, object is inextensible');
    }

    slot = __Porffor_object_add(obj, key, hash, flags) + 1;
  } else {
    // existing entry, check and maybe modify it
    const tail: i32 = __Porffor_object_slotFlags(obj, slot - 1);

    if ((tail & 0b0010) == 0) {
      // not already configurable, check to see if we can redefine
      let err: boolean = false;

      // descriptor type (accessor/data) and/or flags (other than writable) have changed
      if ((tail & 0b0111) != (flags & 0b0111)) {
        err = true;
      } else if ((tail & 0b1000) == 0) {
        // already non-writable only checks
        // trying to change writable false -> true
        if (flags & 0b1000) {
          err = true;
        } else {
          // if already non-writable, check value isn't being changed
          err = !__Object_is(__Porffor_object_slotValue(obj, slot - 1), value);
        }
      }

      if (err) throw new TypeError('Cannot redefine property');
    }
    __Porffor_object_setSlotFlags(obj, slot - 1, flags);
  }

  __Porffor_object_slotWrite(obj, slot - 1, value);
  if ((flags & 0b1000) == 0) __Porffor_object_markSetKey(hash);
};

export const __Porffor_object_defineAccessor = (obj: any, key: any, get: any, set: any, flags: i32): void => {
  if (Porffor.type(obj) != Porffor.TYPES.object) {
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return;
  }

  const hash: i32 = __Porffor_object_hash(key);
  let slot: i32 = __Porffor_object_find(obj, key, hash);
  const getRaw: i32 = Porffor.IR.ptr(get);
  const setRaw: i32 = Porffor.IR.ptr(set);

  if (slot == 0) {
    // add new entry
    // check if object is inextensible
    if (__Porffor_object_isInextensible(obj)) {
      throw new TypeError('Cannot define property, object is inextensible');
    }

    slot = __Porffor_object_add(obj, key, hash, flags) + 1;
  } else {
    // existing entry, check and maybe modify it
    const tail: i32 = __Porffor_object_slotFlags(obj, slot - 1);

    if ((tail & 0b0010) == 0) {
      // not already configurable, check to see if we can redefine
      let err: boolean = false;

      // descriptor type (accessor/data) and/or flags (other than writable) have changed
      if ((tail & 0b0111) != (flags & 0b0111)) {
        err = true;
      } else if ((tail & 0b1000) == 0) {
        // trying to change writable false -> true
        if (flags & 0b1000) err = true;
        if (Porffor.IR.loadI32(__Porffor_object_slotPtr(obj, slot - 1), 0) != getRaw) err = true;
        if (Porffor.IR.loadI32(__Porffor_object_slotPtr(obj, slot - 1), 4) != setRaw) err = true;
      }

      if (err) throw new TypeError('Cannot redefine property');
    }
    __Porffor_object_setSlotFlags(obj, slot - 1, flags);
  }

  __Porffor_object_slotWriteAccessor(obj, slot - 1, getRaw, setRaw);
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, get);
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, set);
};

export const __Porffor_object_delete = (obj: any, key: any): boolean => {
  if (Porffor.IR.ptr(obj) == 0) throw new TypeError('Cannot delete property of null');

  const trueType: i32 = Porffor.type(obj);
  if (Porffor.comptime.flag`hasFunc.Proxy`) {
    if (trueType == Porffor.TYPES.proxy) return __Porffor_proxy_delete(obj, ecma262.ToPropertyKey(key));
  }
  if (Porffor.fastAnd(trueType >= Porffor.TYPES.uint8clampedarray, trueType <= Porffor.TYPES.float64array)) {
    const n: any = __Porffor_typedArray_numericKey(ecma262.ToPropertyKey(key));
    if (Porffor.type(n) == Porffor.TYPES.number) return !__Porffor_typedArray_validIndex(obj, n);
  }

  if (trueType == Porffor.TYPES.array) {
    key = ecma262.ToPropertyKey(key);
    const index: i32 = __Porffor_array_propertyKeyIndex(key);
    if (index != -1) {
      if (__Porffor_array_has(obj as any[], index)) {
        if (Porffor.IR.loadI32(obj, 8) & 0x40000000) return false;
        __Porffor_array_delete(obj as any[], index);
        // one stored far past the end before there was room for it
        if (__Porffor_object_underlyingPtr(obj) == 0) return true;
      }

      if (__Porffor_object_underlyingPtr(obj) == 0) return true;
    }
  }

  if (Porffor.type(obj) != Porffor.TYPES.object) {
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return true;
  }

  const entryPtr: i32 = __Porffor_object_lookup(obj, key, __Porffor_object_hash(key));
  if (entryPtr == 0) {
    // not found, stop
    return true;
  }

  const tail: i32 = Porffor.IR.loadU16(entryPtr, 16);
  if (!(tail & 0b0010)) {
    // not configurable
    return false;
  }

  __Porffor_object_removeEntry(obj, entryPtr);
  return true;
};

export const __Porffor_object_deleteStrict = (obj: any, key: any): boolean => {
  if (Porffor.IR.ptr(obj) == 0) throw new TypeError('Cannot delete property of null');
  if (Porffor.comptime.flag`hasFunc.Proxy`) {
    if (Porffor.type(obj) == Porffor.TYPES.proxy) {
      if (!__Porffor_proxy_delete(obj, ecma262.ToPropertyKey(key))) throw new TypeError('Cannot delete proxy property');
      return true;
    }
  }

  const trueType: i32 = Porffor.type(obj);
  if (Porffor.fastAnd(trueType >= Porffor.TYPES.uint8clampedarray, trueType <= Porffor.TYPES.float64array)) {
    const n: any = __Porffor_typedArray_numericKey(ecma262.ToPropertyKey(key));
    if (Porffor.type(n) == Porffor.TYPES.number) {
      if (!__Porffor_typedArray_validIndex(obj, n)) return true;
      throw new TypeError('Cannot delete typed array element');
    }
  }

  if (trueType == Porffor.TYPES.array) {
    key = ecma262.ToPropertyKey(key);
    const index: i32 = __Porffor_array_propertyKeyIndex(key);
    if (index != -1) {
      if (__Porffor_array_has(obj as any[], index)) {
        if (Porffor.IR.loadI32(obj, 8) & 0x40000000) throw new TypeError('Cannot delete non-configurable property of array');
        __Porffor_array_delete(obj as any[], index);
        // one stored far past the end before there was room for it
        if (__Porffor_object_underlyingPtr(obj) == 0) return true;
      }

      if (__Porffor_object_underlyingPtr(obj) == 0) return true;
    }
  }

  if (Porffor.type(obj) != Porffor.TYPES.object) {
    obj = __Porffor_object_underlying(obj);
    if (Porffor.type(obj) != Porffor.TYPES.object) return true;
  }

  const entryPtr: i32 = __Porffor_object_lookup(obj, key, __Porffor_object_hash(key));
  if (entryPtr == 0) {
    // not found, stop
    return true;
  }

  const tail: i32 = Porffor.IR.loadU16(entryPtr, 16);
  if (!(tail & 0b0010)) {
    // not configurable
    throw new TypeError('Cannot delete non-configurable property of object');
  }

  __Porffor_object_removeEntry(obj, entryPtr);
  return true;
};

export const __Porffor_object_removeEntry = (obj: any, entryPtr: i32): void => {
  const ind: i32 = (entryPtr - __Porffor_object_entriesPtr(obj)) / 20;

  // decrement size
  __Porffor_object_icInvalidate(obj);
  let size: i32 = Porffor.IR.loadU16(obj, 0);
  Porffor.IR.storeU16(obj, 0, --size);
  // a key index rebuilds on its next lookup
  if (Porffor.IR.loadU8(obj, 4) & 0b1000) Porffor.IR.storeU8(obj, 4, Porffor.IR.loadU8(obj, 4) | 0b100000);

  if (size > ind) {
    Porffor.IR.copy(entryPtr, entryPtr + 20, (size - ind) * 20);
  }
};


// used for { foo: 5 }
export const __Porffor_object_expr_init = (obj: any, key: any, value: any): void => {
  if (Porffor.type(obj) != Porffor.TYPES.object) obj = __Porffor_object_underlying(obj);

  const hash: i32 = __Porffor_object_hash(key);
  let slot: i32 = __Porffor_object_find(obj, key, hash);
  if (slot == 0) {
    slot = __Porffor_object_add(obj, key, hash, 0b1110) + 1;
  } else {
    __Porffor_object_setSlotFlags(obj, slot - 1, 0b1110);
  }

  __Porffor_object_slotWrite(obj, slot - 1, value);
};

// used for { get foo() {} }
export const __Porffor_object_expr_get = (obj: any, key: any, get: any): void => {
  if (Porffor.type(obj) != Porffor.TYPES.object) obj = __Porffor_object_underlying(obj);

  const hash: i32 = __Porffor_object_hash(key);
  let slot: i32 = __Porffor_object_find(obj, key, hash);
  let set: any = undefined;
  if (slot == 0) {
    slot = __Porffor_object_add(obj, key, hash, 0b1111) + 1;
  } else {
    const tail: i32 = __Porffor_object_slotFlags(obj, slot - 1);
    // keep the other half of an existing accessor
    if (tail & 0b0001) set = __Porffor_object_slotSetter(obj, slot - 1);
    __Porffor_object_setSlotFlags(obj, slot - 1, 0b1111);
  }

  __Porffor_object_slotWriteAccessor(obj, slot - 1, get, set);
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, get);
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, set);
};

// used for { set foo(v) {} }
export const __Porffor_object_expr_set = (obj: any, key: any, set: any): void => {
  if (Porffor.type(obj) != Porffor.TYPES.object) obj = __Porffor_object_underlying(obj);

  const hash: i32 = __Porffor_object_hash(key);
  let slot: i32 = __Porffor_object_find(obj, key, hash);
  let get: any = undefined;
  if (slot == 0) {
    slot = __Porffor_object_add(obj, key, hash, 0b1111) + 1;
  } else {
    const tail: i32 = __Porffor_object_slotFlags(obj, slot - 1);
    // keep the other half of an existing accessor
    if (tail & 0b0001) get = __Porffor_object_slotGetter(obj, slot - 1);
    __Porffor_object_setSlotFlags(obj, slot - 1, 0b1111);
  }

  __Porffor_object_slotWriteAccessor(obj, slot - 1, get, set);
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, get);
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, set);
};


// used for { foo: 5 }
export const __Porffor_object_class_value = (obj: any, key: any, value: any): void => {
  if (Porffor.type(obj) != Porffor.TYPES.object) obj = __Porffor_object_underlying(obj);

  const hash: i32 = __Porffor_object_hash(key);
  let slot: i32 = __Porffor_object_find(obj, key, hash);
  if (slot == 0) {
    if (__Porffor_object_isInextensible(obj)) {
      throw new TypeError('Cannot define property, object is inextensible');
    }
    slot = __Porffor_object_add(obj, key, hash, 0b1110) + 1;
  } else {
    if ((__Porffor_object_slotFlags(obj, slot - 1) & 0b0010) == 0) throw new TypeError('Cannot redefine property');
    __Porffor_object_setSlotFlags(obj, slot - 1, 0b1110);
  }

  __Porffor_object_slotWrite(obj, slot - 1, value);
};

// used for { foo() {} }
export const __Porffor_object_class_method = (obj: any, key: any, value: any): void => {
  if (Porffor.type(obj) != Porffor.TYPES.object) obj = __Porffor_object_underlying(obj);

  const hash: i32 = __Porffor_object_hash(key);
  let slot: i32 = __Porffor_object_find(obj, key, hash);
  if (slot == 0) {
    if (__Porffor_object_isInextensible(obj)) {
      throw new TypeError('Cannot define property, object is inextensible');
    }
    slot = __Porffor_object_add(obj, key, hash, 0b1010) + 1;
  } else {
    if ((__Porffor_object_slotFlags(obj, slot - 1) & 0b0010) == 0) throw new TypeError('Cannot redefine property');
    __Porffor_object_setSlotFlags(obj, slot - 1, 0b1010);
  }

  __Porffor_object_slotWrite(obj, slot - 1, value);
};

// used for { get foo() {} }
export const __Porffor_object_class_get = (obj: any, key: any, get: any): void => {
  if (Porffor.type(obj) != Porffor.TYPES.object) obj = __Porffor_object_underlying(obj);

  const hash: i32 = __Porffor_object_hash(key);
  let slot: i32 = __Porffor_object_find(obj, key, hash);
  let set: any = undefined;
  if (slot == 0) {
    if (__Porffor_object_isInextensible(obj)) {
      throw new TypeError('Cannot define property, object is inextensible');
    }
    slot = __Porffor_object_add(obj, key, hash, 0b1011) + 1;
  } else {
    const tail: i32 = __Porffor_object_slotFlags(obj, slot - 1);
    if ((tail & 0b0010) == 0) throw new TypeError('Cannot redefine property');
    // keep the other half of an existing accessor
    if (tail & 0b0001) set = __Porffor_object_slotSetter(obj, slot - 1);
    __Porffor_object_setSlotFlags(obj, slot - 1, 0b1011);
  }

  __Porffor_object_slotWriteAccessor(obj, slot - 1, get, set);
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, get);
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, set);
};

// used for { set foo(v) {} }
export const __Porffor_object_class_set = (obj: any, key: any, set: any): void => {
  if (Porffor.type(obj) != Porffor.TYPES.object) obj = __Porffor_object_underlying(obj);

  const hash: i32 = __Porffor_object_hash(key);
  let slot: i32 = __Porffor_object_find(obj, key, hash);
  let get: any = undefined;
  if (slot == 0) {
    if (__Porffor_object_isInextensible(obj)) {
      throw new TypeError('Cannot define property, object is inextensible');
    }
    slot = __Porffor_object_add(obj, key, hash, 0b1011) + 1;
  } else {
    const tail: i32 = __Porffor_object_slotFlags(obj, slot - 1);
    if ((tail & 0b0010) == 0) throw new TypeError('Cannot redefine property');
    // keep the other half of an existing accessor
    if (tail & 0b0001) get = __Porffor_object_slotGetter(obj, slot - 1);
    __Porffor_object_setSlotFlags(obj, slot - 1, 0b1011);
  }

  __Porffor_object_slotWriteAccessor(obj, slot - 1, get, set);
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, get);
  Porffor.IR.gcBarrierValue(obj, Porffor.TYPES.object, set);
};

// training builds (PORF_TYPE_PROFILE=1 at compile time): what each property read site returned, by type, keyed by its
// inline cache slot. PORTH_TYPE_PROFILE=<seconds> counts from then; every 2^24 reads the sites' summary is printed
export const __Porffor_typeProfile = (site: i32, value: any): void => {
  Porffor.c`{
    static int on = -1; static double after = 0; static unsigned long long total;
    static unsigned sites[65536]; static unsigned masks[65536]; static unsigned long long counts[65536];
    // what each ${site} returned over the whole run, rewritten to PORTH_TYPE_PROFILE_OUT with each summary as
    // "${site} mask count" lines (scripts/type-feedback.mjs joins them with the build's ${site} names)
    static unsigned allmasks[65536]; static unsigned long long allcounts[65536];
    static const char* out_path = 0;
    if (on < 0) { const char* s = getenv("PORTH_TYPE_PROFILE"); on = s != 0; after = s ? atof(s) * 1000.0 : 0; out_path = getenv("PORTH_TYPE_PROFILE_OUT"); }
    if (on && porf_performance_now() >= after) {
      const unsigned t = (unsigned)porf_jv_type(${value});
      unsigned h = ((unsigned)${site} * 2654435761u) >> 16;
      for (int n = 0; n < 65536; n++, h = (h + 1) & 65535u) {
        if (sites[h] == 0) { sites[h] = (unsigned)${site}; masks[h] = 0; counts[h] = 0; }
        if (sites[h] == (unsigned)${site}) {
          const unsigned bit = 1u << (t == 1 ? 1 : t == 0 ? 0 : t == 2 ? 2 : t == 7 ? 3 : t == 72 ? 4 : t == 6 ? 5 : (t & 0x80) ? 6 : t >= 0x40 && t < 0x50 ? 7 : 8);
          masks[h] |= bit; counts[h]++; allmasks[h] |= bit; allcounts[h]++;
          break;
        }
      }
      if ((++total & ((1u << 24) - 1)) == 0) {
        // reads at sites that only ever gave numbers, only objects (incl. arrays, functions), anything else
        unsigned long long num = 0, obj = 0, mixednum = 0, other = 0; unsigned nsites = 0, numsites = 0;
        for (int i = 0; i < 65536; i++) {
          if (sites[i] == 0 || counts[i] == 0) continue;
          nsites++;
          const unsigned m = masks[i];
          if (m == (1u << 1)) { num += counts[i]; numsites++; }
            else if ((m & ~((1u << 3) | (1u << 4) | (1u << 5))) == 0) obj += counts[i];
            else if (m & (1u << 1)) mixednum += counts[i];
            else other += counts[i];
          counts[i] = 0; masks[i] = 0;
        }
        const double all = (double)(num + obj + mixednum + other);
        fprintf(stderr, "porth: type profile, %u sites read (%u number-only): numbers only %.1f%%, objects only %.1f%%, numbers and others %.1f%%, other %.1f%%\n",
          nsites, numsites, 100.0 * num / all, 100.0 * obj / all, 100.0 * mixednum / all, 100.0 * other / all);
      }
      // at each power of two (a short run writes too), then every 2^22 reads
      if (out_path && ((total & (total - 1)) == 0 || (total & ((1u << 22) - 1)) == 0)) {
        FILE* f = fopen(out_path, "wb");
        if (f) {
          for (int i = 0; i < 65536; i++) if (sites[i] != 0 && allcounts[i] != 0) fprintf(f, "%u %u %llu\n", sites[i], allmasks[i], allcounts[i]);
          fclose(f);
        }
      }
    }
  }`;
};
