export async function onRequestGet(context) {
  const { params, env } = context;
  const id = params.id;
  if (!env.PDF_SHARE) {
    return new Response('storage not bound', { status: 500 });
  }
  const metaRaw = await env.PDF_SHARE.get(id + ':meta');
  if (!metaRaw) {
    return new Response('not found', { status: 404 });
  }
  let meta;
  try { meta = JSON.parse(metaRaw); } catch (e) {
    return new Response('bad meta', { status: 500 });
  }
  const { readable, writable } = new TransformStream();
  const writer = writable.getWriter();
  (async () => {
    try {
      for (let i = 0; i < meta.chunks; i++) {
        const val = await env.PDF_SHARE.get(id + ':' + i, 'arrayBuffer');
        if (val) await writer.write(new Uint8Array(val));
      }
    } catch (e) {
      // ignore
    } finally {
      try { await writer.close(); } catch (e) {}
    }
  })();
  const headers = {
    'Content-Type': meta.type || 'application/octet-stream',
    'Content-Disposition': 'attachment; filename="' + (meta.name || 'file.pdf').replace(/"/g, '') + '"',
  };
  if (meta.size) headers['Content-Length'] = String(meta.size);
  return new Response(readable, { headers });
}
