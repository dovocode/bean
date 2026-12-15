import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {runInNewContext} from "node:vm";
import * as app from "./app.mjs";

const handlers = new Map();
let queued;
const host = {
  IO:{sleep:"sleep"}, Audio:{open:"open",write:"write",close:"close"},
  Window:{frame:"frame",close:"release"}, Unit:"unit", Con:"cons", Nil:"nil",
  CID: name => name, performance:{now:() => 43},
  io_tup: (...xs) => xs, io_fail: code => ({error:code}), io_done: x => x,
  io_park_on: (fd,write,k,more,due) => {
    assert(!queued && !fd && !write);
    queued = {k,more,due};
  },
  io_eff: (name,fn) => {
    assert(!handlers.has(name));
    handlers.set(name,fn);
  },
};
function invoke(name,...args) {
  assert(handlers.has(name),"missing handler " + name);
  return handlers.get(name)(...args);
}
assert.throws(() => invoke("sleep",7), /missing handler/);
for (const file of ["sleep","audio_open","audio_write","audio_close","window_frame","window_close"]) {
  runInNewContext(readFileSync(file+".js","utf8"), host);
}
let resumed = 0;
invoke("sleep",7,unit => {
  assert.equal(unit.$,"unit");
  resumed++;
});
function tick(now) {
  if (!queued || queued.due > now) return;
  const {k,more} = queued;
  queued = undefined;
  k(more());
}
tick(49);
assert.equal(resumed,0);
tick(50);
tick(51);
assert.equal(resumed,1);

assert.equal(invoke("open",1).error,22);
const audio = invoke("open",48000);
const window = {};
let session = app.open(false,0);
const samples = {$:"cons",tail:{$:"cons",tail:{$:"nil"}}};
let releases = 0;
const seen = [];
for (const event of [app.pressed(), app.idle(), app.focus_lost(), app.quit(), app.pressed()]) {
  const running = session.tag === "open";
  session = app.update(session,event);
  if (!running) continue;
  if (session.tag === "closed") {
    assert.equal(invoke("close",audio).$,"unit");
    assert.equal(invoke("release",window).$,"unit");
    releases++;
    continue;
  }
  if (event.tag === "pressed") invoke("write",audio,samples);
  assert.equal(audio.queued,app.queued_frames(session));
  const [handle,frame,events] = invoke("frame",window,app.pixel(session));
  assert.equal(handle,window);
  assert.equal(events.$,"nil");
  seen.push(frame);
}
assert.deepEqual(seen,[255,255,0]);
assert.equal(releases,1);
assert.equal(app.queued_frames(session),0);
assert.deepEqual(session,app.closed());
