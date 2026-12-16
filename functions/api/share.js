export async function onRequestPost(context) {
  const { request, env } = context;
  if (!env.PDF_SHARE) {
    return json({ error: 'storage not bound' }, 500);
  }
  const filename = (request.headers.get('X-Filename') || 'file.pdf').slice(0, 200);
  const contentType = request.headers.get('Content-Type') || 'application/pdf';
  const id = crypto.randomUUID();
  const CHUNK = 20 * 1024 * 1024;
  const TTL = 86400; // 24 hours
  let chunks = 0;
  let size = 0;
  const reader = request.body.getReader();
  let buffer = new Uint8Array(0);
  while (true) {
    const { done, value } = await reader.read();
    if (done) break;
    // append value to buffer
    const merged = new Uint8Array(buffer.length + value.length);
    merged.set(buffer, 0);
    merged.set(value, buffer.length);
    buffer = merged;
    size += value.length;
    // flush full chunks
    while (buffer.length >= CHUNK) {
      const chunk = buffer.slice(0, CHUNK);
      await env.PDF_SHARE.put(id + ':' + chunks, chunk, { expirationTtl: TTL });
      chunks++;
      buffer = buffer.slice(CHUNK);
    }
  }
  // flush remainder (or one empty chunk if file empty)
  if (buffer.length > 0 || chunks === 0) {
    await env.PDF_SHARE.put(id + ':' + chunks, buffer, { expirationTtl: TTL });
    chunks++;
  }
  const meta = { name: filename, type: contentType, size, chunks };
  await env.PDF_SHARE.put(id + ':meta', JSON.stringify(meta), { expirationTtl: TTL });
  return json({ id, url: '/s/' + id });
}

function json(obj, status = 200) {
  return new Response(JSON.stringify(obj), {
    status,
    headers: { 'Content-Type': 'application/json' },
  });
}
