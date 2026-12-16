// Local persistence (IndexedDB). Everything stays on this device.
const DB_NAME = 'pdfcomp.browser.v1';
const DB_VER = 1;
let dbPromise = null;

function openDb() {
  if (!dbPromise) {
    dbPromise = new Promise((resolve, reject) => {
      let req;
      try { req = indexedDB.open(DB_NAME, DB_VER); } catch (e) { reject(e); return; }
      req.onupgradeneeded = () => {
        const d = req.result;
        for (const s of ['meta', 'files', 'units', 'pilot']) {
          if (!d.objectStoreNames.contains(s)) d.createObjectStore(s);
        }
      };
      req.onsuccess = () => resolve(req.result);
      req.onerror = () => reject(req.error);
      req.onblocked = () => reject(new Error('db-blocked'));
    });
  }
  return dbPromise;
}

function wrap(request) {
  return new Promise((resolve, reject) => {
    request.onsuccess = () => resolve(request.result);
    request.onerror = () => reject(request.error);
  });
}

async function get(store, key) {
  const d = await openDb();
  return wrap(d.transaction(store, 'readonly').objectStore(store).get(key));
}

async function put(store, key, value) {
  const d = await openDb();
  return new Promise((resolve, reject) => {
    const t = d.transaction(store, 'readwrite');
    t.objectStore(store).put(value, key);
    t.oncomplete = () => resolve();
    t.onerror = () => reject(t.error || new Error('idb-error'));
    t.onabort = () => reject(t.error || new Error('idb-abort'));
  });
}

async function del(store, key) {
  const d = await openDb();
  return new Promise((resolve, reject) => {
    const t = d.transaction(store, 'readwrite');
    t.objectStore(store).delete(key);
    t.oncomplete = () => resolve();
    t.onerror = () => reject(t.error || new Error('idb-error'));
    t.onabort = () => reject(t.error || new Error('idb-abort'));
  });
}

function rangeKeys(store, only) {
  // Returns all keys of a store, optionally filtered by an array-key prefix.
  return openDb().then((d) => new Promise((resolve, reject) => {
    const t = d.transaction(store, 'readonly');
    const req = t.objectStore(store).getAllKeys();
    req.onsuccess = () => {
      const keys = req.result || [];
      resolve(only ? keys.filter((k) => Array.isArray(k) && k[0] === only) : keys);
    };
    req.onerror = () => reject(req.error);
  }));
}

export const metaGet = () => get('meta', 'current');
export const metaPut = (m) => put('meta', 'current', m);
export const metaDelete = () => del('meta', 'current');

export const filePut = (id, blob) => put('files', id, blob);
export const fileGet = (id) => get('files', id);
export const fileDelete = (id) => del('files', id);

export const unitPut = (sess, cfg, idx, value) => put('units', [sess, cfg, idx], value);
export async function unitList(sess, cfg) {
  const keys = (await rangeKeys('units', sess)).filter((k) => k[1] === cfg);
  const out = [];
  for (const key of keys) {
    const v = await get('units', key);
    if (v) out.push(Object.assign({ idx: key[2] }, v));
  }
  out.sort((a, b) => a.idx - b.idx);
  return out;
}

export const pilotGet = (sess, ckey) => get('pilot', [sess, ckey]);
export const pilotPut = (sess, ckey, size) => put('pilot', [sess, ckey], size);

export async function deleteWork(sess) {
  for (const store of ['units', 'pilot']) {
    const keys = await rangeKeys(store, sess).catch(() => []);
    for (const key of keys) await del(store, key).catch(() => {});
  }
}

export async function deleteUnitsCfg(sess, cfg) {
  const keys = (await rangeKeys('units', sess).catch(() => [])).filter((k) => k[1] === cfg);
  for (const key of keys) await del('units', key).catch(() => {});
}

export async function deleteUnitsExcept(sess, keepCfg) {
  const keys = (await rangeKeys('units', sess).catch(() => [])).filter((k) => k[1] !== keepCfg);
  for (const key of keys) await del('units', key).catch(() => {});
}

export async function deleteSession(sess) {
  await deleteWork(sess).catch(() => {});
  await fileDelete('src:' + sess).catch(() => {});
  await fileDelete('out:' + sess).catch(() => {});
}
