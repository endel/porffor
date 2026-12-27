// shared ordered hash table core (Map/Set/WeakMap/WeakSet)
// container: { keys array @0, vals array or 0 @4, buckets @8, bucket capacity @12, tombstones @16, order @20, first live entry @24 }
// order: entries count as numbered in the order they were added, and a walk under way when they move goes on from the
// number it was at. 0 until the map or set is walked, then 1 while each one's number is its index, then { how many moved
// i32 @0, the number of the first after them f64 @8, their numbers f64 @16 }, another each time (weakmaps: an index)
// buckets: 8 bytes, lazily allocated: i32 0 = empty, -1 = deleted, else key index + 1; then the key's pointer when
// it is an object or symbol (0 else, and once deleted), so identity lookups match without reading the keys
// deleted dense entries: key type byte 0xff (value 0)

export const __Porffor_hashIdentity = (key: any): i32 => {
  let hash: i32 = Porffor.IR.ptr(key);
  hash = hash >>> 3;
  hash ^= hash >>> 16;
  hash *= 0x7feb352d;
  hash ^= hash >>> 15;
  return hash;
};

// a bucket's tag: an object's pointer, which lookupId matches alone; a string's or number's hash, moved up
// and odd so it is never a pointer, which findSlot compares before the strings and grow places them by
export const __Porffor_hashtableTag = (key: any, hash: i32): i32 => {
  const t: i32 = Porffor.type(key);
  if (Porffor.fastOr(t == Porffor.TYPES.string, t == Porffor.TYPES.bytestring, t == Porffor.TYPES.number)) return (hash << 1) | 1;
  if (Porffor.fastOr(t == Porffor.TYPES.boolean, t == Porffor.TYPES.undefined, t == Porffor.TYPES.bigint)) return 0;
  return Porffor.IR.ptr(key);
};

export const __Porffor_hashSvz = (key: any): i32 => {
  const t: i32 = Porffor.type(key);
  if (Porffor.fastOr(t == Porffor.TYPES.string, t == Porffor.TYPES.bytestring)) {
    return __Porffor_object_hash(key);
  }

  if (t == Porffor.TYPES.number) {
    // an int32 (and -0) hashes as itself: no f64 remainder
    const ik: i32 = key | 0;
    if (ik == key) {
      let h: i32 = ik;
      h ^= h >>> 16;
      h *= 0x7feb352d;
      h ^= h >>> 15;
      return h;
    }
    if (key != key) return 0x7ff8;
    if (key == 0) return 0;

    // fold first: the identity path truncates f64 -> i32 saturating, sending every |key| >= 2^31 to one bucket
    let hash: i32 = key % 2147483648;
    hash ^= hash >>> 16;
    hash *= 0x7feb352d;
    hash ^= hash >>> 15;
    return hash;
  }

  return __Porffor_hashIdentity(key);
};

export const __Porffor_hashtableFindSlot = (container: any, key: any, hash: i32): i32 => {
  const keys: any[] = Porffor.IR.loadI32(container, 0);
  const keysEntries: i32 = Porffor.IR.loadI32(keys, 4);
  const buckets: i32 = Porffor.IR.loadI32(container, 8);
  const capacity: i32 = Porffor.IR.loadI32(container, 12);

  const tk0: i32 = Porffor.type(key);
  const hashTag: i32 = Porffor.fastOr(tk0 == Porffor.TYPES.string, tk0 == Porffor.TYPES.bytestring, tk0 == Porffor.TYPES.number) ? (hash << 1) | 1 : 0;
  let slot: i32 = hash & (capacity - 1);
  while (true) {
    const entry: i32 = Porffor.IR.loadI32(buckets + slot * 8, 0);
    if (entry == 0) return -1;

    // a string or number: entries tagged with another hash are other keys
    if (Porffor.fastAnd(entry != -1, Porffor.fastOr(hashTag == 0, Porffor.IR.loadI32(buckets + slot * 8, 4) == hashTag))) {
      const keyPtr: i32 = keysEntries + (entry - 1) * 8;
      let existing: any = Porffor.IR.loadJv(keyPtr, 0);

      // the same type and pointer is the same key (a string looked up by the one it was stored with: no compare)
      const te: i32 = Porffor.type(existing);
      const tk: i32 = Porffor.type(key);
      if (te == tk && te != Porffor.TYPES.number && Porffor.IR.ptr(existing) == Porffor.IR.ptr(key)) return slot;
      // objects, booleans, undefined, null: equal only as the same type and pointer, just tested
      if (tk == Porffor.TYPES.number) {
        // numbers inline: equal, or both NaN (SameValueZero)
        if (te == Porffor.TYPES.number) {
          if (existing == key) return slot;
          if (Porffor.fastAnd(existing != existing, key != key)) return slot;
        }
      } else if (Porffor.fastOr(tk == Porffor.TYPES.string, tk == Porffor.TYPES.bytestring, tk == Porffor.TYPES.bigint)) {
        if (__ecma262_SameValueZero(existing, key)) return slot;
      }
    }

    slot = (slot + 1) & (capacity - 1);
  }
};

export const __Porffor_hashtableInsert = (container: any, hash: any, index: any, tag: i32): void => {
  const buckets: i32 = Porffor.IR.loadI32(container, 8);
  const capacity: i32 = Porffor.IR.loadI32(container, 12);

  let slot: i32 = hash & (capacity - 1);
  while (true) {
    const entry: i32 = Porffor.IR.loadI32(buckets + slot * 8, 0);
    if (Porffor.fastOr(entry == 0, entry == -1)) {
      Porffor.IR.storeI32(buckets + slot * 8, 0, index + 1);
      Porffor.IR.storeI32(buckets + slot * 8, 4, tag);
      return;
    }

    slot = (slot + 1) & (capacity - 1);
  }
};

export const __Porffor_hashtableRebuild = (container: any, newCapacity: any): void => {
  const capacity: i32 = newCapacity;
  const buckets: i32 = Porffor.malloc(capacity * 8);
  Porffor.IR.fill(buckets, 0, capacity * 8);
  Porffor.IR.storeI32(container, 8, buckets);
  Porffor.IR.storeI32(container, 12, capacity);
  Porffor.IR.gcBarrier(container, Porffor.type(container));

  const keys: any[] = Porffor.IR.loadI32(container, 0);
  const keysEntries: i32 = Porffor.IR.loadI32(keys, 4);
  const len: i32 = keys.length;
  for (let i: i32 = 0; i < len; i++) {
    const keyPtr: i32 = keysEntries + i * 8;
    if (Porffor.IR.loadU64(keyPtr, 0) == -1) continue;

    let key: any = Porffor.IR.loadJv(keyPtr, 0);

    const h: i32 = __Porffor_hashSvz(key);
    __Porffor_hashtableInsert(container, h, i, __Porffor_hashtableTag(key, h));
  }
};

// more buckets, the same entries: a string or number goes by its tag, not read again
export const __Porffor_hashtableGrow = (container: any, newCapacity: i32): void => {
  // room for the keys and values these buckets take, plus the one that makes them grow again
  const room: i32 = (newCapacity >> 1) + 1;
  const keys: any[] = Porffor.IR.loadI32(container, 0);
  __Porffor_array_ensure(keys, room);
  const vals: i32 = Porffor.IR.loadI32(container, 4);
  if (vals != 0) {
    const valsArr: any[] = vals;
    __Porffor_array_ensure(valsArr, room);
  }

  const buckets: i32 = Porffor.malloc(newCapacity * 8);
  Porffor.IR.fill(buckets, 0, newCapacity * 8);
  const old: i32 = Porffor.IR.loadI32(container, 8);
  const oldCapacity: i32 = Porffor.IR.loadI32(container, 12);
  Porffor.IR.storeI32(container, 8, buckets);
  Porffor.IR.storeI32(container, 12, newCapacity);
  Porffor.IR.gcBarrier(container, Porffor.type(container));

  const keysEntries: i32 = Porffor.IR.loadI32(keys, 4);
  const mask: i32 = newCapacity - 1;
  for (let i: i32 = 0; i < oldCapacity; i++) {
    const entry: i32 = Porffor.IR.loadI32(old + i * 8, 0);
    if (Porffor.fastOr(entry == 0, entry == -1)) continue;

    const tag: i32 = Porffor.IR.loadI32(old + i * 8, 4);
    let hash: i32 = tag >>> 1;
    if ((tag & 1) == 0) {
      const key: any = Porffor.IR.loadJv(keysEntries + (entry - 1) * 8, 0);
      hash = __Porffor_hashSvz(key);
    }

    let slot: i32 = hash & mask;
    while (Porffor.IR.loadI32(buckets + slot * 8, 0) != 0) slot = (slot + 1) & mask;
    Porffor.IR.storeI32(buckets + slot * 8, 0, entry);
    Porffor.IR.storeI32(buckets + slot * 8, 4, tag);
  }
};

export const __Porffor_hashtableNumber = (order: i32, index: i32): f64 => {
  if (order == 1) return index;
  const moved: i32 = Porffor.IR.loadI32(order, 0);
  if (index < moved) return Porffor.IR.loadF64(order + index * 8, 16);
  return Porffor.IR.loadF64(order, 8) + (index - moved);
};

// a walked table's order once only left of its entries remain, without their numbers yet
export const __Porffor_hashtableNewOrder = (container: any, left: i32): i32 => {
  const keys: any[] = Porffor.IR.loadI32(container, 0);
  const next: f64 = __Porffor_hashtableNumber(Porffor.IR.loadI32(container, 20), keys.length);
  const order: i32 = Porffor.malloc(16 + left * 8);
  Porffor.IR.gcBarrier(order, Porffor.TYPES.bytestring); // nothing to trace in it
  Porffor.IR.storeI32(order, 0, left);
  Porffor.IR.storeF64(order, 8, next);
  Porffor.IR.storeI32(container, 20, order);
  Porffor.IR.gcBarrier(container, Porffor.type(container));
  return order;
};

// the index of what a walk has next that was at index when the table's order was old
export const __Porffor_hashtableWalk = (container: any, old: i32, index: i32): i32 => {
  const at: f64 = __Porffor_hashtableNumber(old, index);
  const order: i32 = Porffor.IR.loadI32(container, 20);
  const moved: i32 = Porffor.IR.loadI32(order, 0);
  const past: f64 = at - Porffor.IR.loadF64(order, 8);
  if (past >= 0) return moved + past;

  let lo: i32 = 0;
  let hi: i32 = moved;
  while (lo < hi) {
    const mid: i32 = (lo + hi) >>> 1;
    if (Porffor.IR.loadF64(order + mid * 8, 16) < at) lo = mid + 1;
      else hi = mid;
  }
  return lo;
};

// the next index of a walk that keeps it in rec[1] and the order in rec[7], when that isn't the table's: at the first step,
// and when entries have moved since the last
export const __Porffor_hashtableStep = (container: any, rec: any[]): i32 => {
  let order: i32 = Porffor.IR.loadI32(container, 20);
  let i: i32 = rec[1];
  if (order == 0) {
    order = 1;
    Porffor.IR.storeI32(container, 20, 1);
  } else if (i != 0) {
    i = __Porffor_hashtableWalk(container, Porffor.IR.loadI32(Porffor.IR.loadI32(rec, 4) + 56, 0), i);
  }
  if (i == 0) i = Porffor.IR.loadI32(container, 24);
  rec[7] = Porffor.as(order, Porffor.TYPES.bytestring);
  return i;
};

export const __Porffor_hashtableCompact = (container: any): void => {
  const keys: any[] = Porffor.IR.loadI32(container, 0);
  const keysEntries: i32 = Porffor.IR.loadI32(keys, 4);
  const vals: i32 = Porffor.IR.loadI32(container, 4);
  let valsEntries: i32 = 0;
  if (vals != 0) valsEntries = Porffor.IR.loadI32(vals, 4);

  const len: i32 = keys.length;
  let old: i32 = Porffor.IR.loadI32(container, 20);
  let order: i32 = 0;
  if (Porffor.type(container) == Porffor.TYPES.weakmap) {
    Porffor.IR.storeI32(container, 20, 0);
    old = 0;
  }
  if (old != 0) order = __Porffor_hashtableNewOrder(container, len - Porffor.IR.loadI32(container, 16));

  let out: i32 = 0;
  for (let i: i32 = 0; i < len; i++) {
    const keyPtr: i32 = keysEntries + i * 8;
    if (Porffor.IR.loadU64(keyPtr, 0) == -1) continue;

    if (order != 0) Porffor.IR.storeF64(order + out * 8, 16, __Porffor_hashtableNumber(old, i));
    if (out != i) {
      const outPtr: i32 = keysEntries + out * 8;
      Porffor.IR.copy(outPtr, keyPtr, 8);

      if (vals != 0) {
        const valPtr: i32 = valsEntries + i * 8;
        const valOutPtr: i32 = valsEntries + out * 8;
        Porffor.IR.copy(valOutPtr, valPtr, 8);
      }
    }
    out += 1;
  }

  keys.length = out;
  // moved entries can land on other cards
  Porffor.IR.gcBarrier(keys, Porffor.TYPES.array);
  if (vals != 0) {
    const valsArr: any[] = vals;
    valsArr.length = out;
    Porffor.IR.gcBarrier(vals, Porffor.TYPES.array);
  }
  Porffor.IR.storeI32(container, 16, 0);
  Porffor.IR.storeI32(container, 24, 0);

  const capacity: i32 = Porffor.IR.loadI32(container, 12);
  __Porffor_hashtableRebuild(container, capacity);
};

// an object or symbol key: found by type and pointer alone, the hash inline (no calls)
export const __Porffor_hashtableLookupId = (container: any, key: any): i32 => {
  const buckets: i32 = Porffor.IR.loadI32(container, 8);
  if (buckets == 0) return -1;
  const mask: i32 = Porffor.IR.loadI32(container, 12) - 1;
  const p: i32 = Porffor.IR.ptr(key);
  let hash: i32 = p >>> 3;
  hash ^= hash >>> 16;
  hash *= 0x7feb352d;
  hash ^= hash >>> 15;
  let slot: i32 = hash & mask;
  while (true) {
    const entry: i32 = Porffor.IR.loadI32(buckets + slot * 8, 0);
    if (entry == 0) return -1;
    // live objects never share a pointer, and a dead key's tag is cleared
    if (Porffor.fastAnd(entry > 0, Porffor.IR.loadI32(buckets + slot * 8, 4) == p)) return entry - 1;
    slot = (slot + 1) & mask;
  }
};

export const __Porffor_hashtableLookup = (container: any, key: any): i32 => {
  const buckets: i32 = Porffor.IR.loadI32(container, 8);
  if (buckets == 0) return -1;

  // an int32 key (or -0): its hash inline, entries of the same tag compared as f64 first
  if (Porffor.type(key) == Porffor.TYPES.number) {
    const ik: i32 = key | 0;
    if (ik == key) {
      const keys: any[] = Porffor.IR.loadI32(container, 0);
      const keysEntries: i32 = Porffor.IR.loadI32(keys, 4);
      const mask: i32 = Porffor.IR.loadI32(container, 12) - 1;
      let h: i32 = ik;
      h ^= h >>> 16;
      h *= 0x7feb352d;
      h ^= h >>> 15;
      const tag: i32 = (h << 1) | 1;
      let slot: i32 = h & mask;
      while (true) {
        const entry: i32 = Porffor.IR.loadI32(buckets + slot * 8, 0);
        if (entry == 0) return -1;
        if (Porffor.fastAnd(Porffor.IR.loadI32(buckets + slot * 8, 4) == tag, entry != -1)) {
          const kp: i32 = keysEntries + (entry - 1) * 8;
          const d: f64 = Porffor.IR.loadF64(kp, 0);
          if (d == ik) return entry - 1;
          // NaN bits: a boxed entry, which may still be a number (a u32 stored in its boxed form)
          if (d != d) {
            const ex: any = Porffor.IR.loadJv(kp, 0);
            if (Porffor.fastAnd(Porffor.type(ex) == Porffor.TYPES.number, ex == ik)) return entry - 1;
          }
        }
        slot = (slot + 1) & mask;
      }
    }
  }

  const slot: i32 = __Porffor_hashtableFindSlot(container, key, __Porffor_hashSvz(key));
  if (slot == -1) return -1;
  return Porffor.IR.loadI32(buckets + slot * 8, 0) - 1;
};

export const __Porffor_hashtableAppend = (container: any, key: any, hash: i32): i32 => {
  const keys: any[] = Porffor.IR.loadI32(container, 0);
  const index: i32 = keys.length;
  Porffor.array.fastPush(keys, key);

  let buckets: i32 = Porffor.IR.loadI32(container, 8);
  if (buckets == 0) {
    __Porffor_hashtableRebuild(container, 8);
    return index;
  }

  const capacity: i32 = Porffor.IR.loadI32(container, 12);
  // grow at half full (tombstones occupy slots): a search that finds nothing ends sooner
  if ((index + 1) * 2 > capacity) {
    if (Porffor.IR.loadI32(container, 16) != 0) {
      // the new key among them
      __Porffor_hashtableCompact(container);
      if (keys.length * 8 > capacity * 3) __Porffor_hashtableGrow(container, capacity * 2);
      return keys.length - 1;
    }

    __Porffor_hashtableGrow(container, capacity * 2);
  }

  __Porffor_hashtableInsert(container, hash, index, __Porffor_hashtableTag(key, hash));
  return index;
};

// called directly by weakmaps so the gc never sees them as maps
export const __Porffor_hashtableSet = (container: any, key: any, value: any): void => {
  const vals: i32 = Porffor.IR.loadI32(container, 4);
  const valsArr: any[] = vals;
  const hash: i32 = __Porffor_hashSvz(key);

  const buckets: i32 = Porffor.IR.loadI32(container, 8);
  if (buckets != 0) {
    if (Porffor.type(key) == Porffor.TYPES.number) {
      const index: i32 = __Porffor_hashtableLookup(container, key);
      if (index != -1) {
        if (vals != 0) valsArr[index] = value;
        return;
      }
    } else {
      const slot: i32 = __Porffor_hashtableFindSlot(container, key, hash);
      if (slot != -1) {
        if (vals != 0) valsArr[Porffor.IR.loadI32(buckets + slot * 8, 0) - 1] = value;
        return;
      }
    }
  }

  // a -0 key is stored as +0 (Map.prototype.set, Set.prototype.add)
  if (Porffor.type(key) == Porffor.TYPES.number) if (key == 0) key = 0;

  // push the value first so vals stays in sync if append compacts both arrays
  if (vals != 0) Porffor.array.fastPush(valsArr, value);
  __Porffor_hashtableAppend(container, key, hash);
};

export const __Porffor_hashtableTombstone = (container: any, key: any, index: any): void => {
  const keys: any[] = Porffor.IR.loadI32(container, 0);
  const keysEntries: i32 = Porffor.IR.loadI32(keys, 4);
  const buckets: i32 = Porffor.IR.loadI32(container, 8);

  const slot: i32 = __Porffor_hashtableFindSlot(container, key, __Porffor_hashSvz(key));
  Porffor.IR.storeI32(buckets + slot * 8, 0, -1);
  Porffor.IR.storeI32(buckets + slot * 8, 4, 0);

  const keyPtr: i32 = keysEntries + index * 8;
  Porffor.IR.storeU64(keyPtr, 0, -1);

  const vals: i32 = Porffor.IR.loadI32(container, 4);
  if (vals != 0) {
    const valPtr: i32 = Porffor.IR.loadI32(vals, 4) + index * 8;
    Porffor.IR.storeJv(valPtr, 0, undefined);
  }

  // compacted on the next grow
  Porffor.IR.storeI32(container, 16, Porffor.IR.loadI32(container, 16) + 1);

  // else taking the oldest entry walks every one deleted before it
  let first: i32 = Porffor.IR.loadI32(container, 24);
  if (index == first) {
    const len: i32 = keys.length;
    while (first < len) {
      if (Porffor.IR.loadU64(keysEntries + first * 8, 0) != -1) break;
      first++;
    }
    Porffor.IR.storeI32(container, 24, first);
  }
};

export const __Porffor_hashtableNew = (withVals: boolean): any => {
  // container last: the gc does not trace it until the caller's barrier
  const keys: any[] = Porffor.array.new(4);
  let vals: any = 0;
  if (withVals) vals = Porffor.array.new(4);

  // 20: a weakmap's index below which every entry is old
  const out: any = Porffor.malloc(28);
  Porffor.IR.storeI32(out, 0, keys);
  Porffor.IR.storeI32(out, 4, vals);
  Porffor.IR.storeI32(out, 8, 0);
  Porffor.IR.storeI32(out, 12, 0);
  Porffor.IR.storeI32(out, 16, 0);
  Porffor.IR.storeI32(out, 20, 0);
  Porffor.IR.storeI32(out, 24, 0);

  return out;
};

export const __Porffor_hashtableClear = (container: any): void => {
  const keys: any[] = Porffor.IR.loadI32(container, 0);
  if (keys.length == 0) return;
  if (Porffor.IR.loadI32(container, 20) != 0) __Porffor_hashtableNewOrder(container, 0);
  Porffor.IR.storeI32(container, 24, 0);
  keys.length = 0;

  const vals: i32 = Porffor.IR.loadI32(container, 4);
  if (vals != 0) {
    const valsArr: any[] = vals;
    valsArr.length = 0;
  }

  // a small bucket table is zeroed and kept: a set cleared and refilled every frame does not regrow from 8
  const buckets: i32 = Porffor.IR.loadI32(container, 8);
  const capacity: i32 = Porffor.IR.loadI32(container, 12);
  if (Porffor.fastAnd(buckets != 0, capacity <= 8192)) {
    Porffor.IR.fill(buckets, 0, capacity * 8);
  } else {
    Porffor.IR.storeI32(container, 8, 0);
    Porffor.IR.storeI32(container, 12, 0);
  }
  Porffor.IR.storeI32(container, 16, 0);
};
