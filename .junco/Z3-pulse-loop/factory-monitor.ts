import { Database } from 'bun:sqlite';
import { existsSync, readdirSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { join } from 'node:path';
import { setTimeout as sleep } from 'node:timers/promises';

// JuncoFrontend duplicates the entire run in RAM. Serve the same client and cursor API from the actual trace instead.
export function serveFactoryMonitor(file:string,port=3000,host='0.0.0.0') {
  const entry=import.meta.resolve('junco-frontend'), assets=['../dist/client/','../client/'].map(s=>fileURLToPath(new URL(s,entry))).find(s=>existsSync(join(s,'index.html')));
  if(!assets)throw Error('Missing built Junco Monitor');
  const files=new Map(readdirSync(assets,{withFileTypes:true}).filter(e=>e.isFile()).map(e=>['/'+e.name,Bun.file(join(assets,e.name))]));
  const db=new Database(file,{readwrite:true,create:false});db.exec('PRAGMA busy_timeout=1000');
  const page=db.query<{seq:number;body:string},[number,number]>('SELECT seq,body FROM events WHERE id>? ORDER BY id LIMIT ?');
  const prune=db.query("DELETE FROM events WHERE id < (SELECT max(id) FROM events)-20000 AND kind NOT IN ('graph','run')");
  const timer=setInterval(()=>{try{prune.run();}catch(e){console.warn('Trace retention:',String(e));}},60_000);timer.unref();
  const encoder=new TextEncoder();
  let server;
  try {server=Bun.serve({port,hostname:host,idleTimeout:0,fetch(req){
    const u=new URL(req.url),path=u.pathname;
    if(req.method!=='GET')return new Response(null,{status:405});
    if(path!=='/api/events' && path!=='/api/events/stream'){
      const asset=files.get(path==='/'?'/index.html':path);return asset?new Response(asset):new Response(null,{status:404});
    }
    let cursor=Number(req.headers.get('Last-Event-ID')??u.searchParams.get('after')??0);
    if(!Number.isSafeInteger(cursor)||cursor<0)return Response.json({error:'Invalid event cursor'},{status:400});
    if(path==='/api/events')return new Response('['+page.all(cursor,20004).map(v=>v.body).join(',')+']',{headers:{'Content-Type':'application/json','Cache-Control':'no-store'}});
    let ended=false;
    const stream=new ReadableStream<Uint8Array>({async pull(controller){
      try{
        const rows=page.all(cursor,64);
        if(rows.length){cursor=rows.at(-1)!.seq;controller.enqueue(encoder.encode(rows.map(r=>`id: ${r.seq}\ndata: ${r.body}\n\n`).join('')));}
        else{await sleep(750);if(!ended)controller.enqueue(encoder.encode(': live\n\n'));}
      }catch(e){if(!ended)controller.error(e);}
    },cancel(){ended=true;}});
    return new Response(stream,{headers:{'Content-Type':'text/event-stream','Cache-Control':'no-cache'}});
  }});}catch(e){clearInterval(timer);db.close();throw e;}
  return {port:server.port,async close(){clearInterval(timer);await server.stop(true);db.close();}};
}
