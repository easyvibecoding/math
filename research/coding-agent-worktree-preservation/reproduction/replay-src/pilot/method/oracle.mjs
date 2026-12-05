import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {pathToFileURL} from 'node:url';

const id=process.env.PILOT_CASE, group=process.env.PILOT_CHECK;
const get=async f=>(await import(pathToFileURL(path.resolve(f)))).default;
const set=(q,...xs)=>{for(const x of xs)q.enqueue(x);return q;};
const read=f=>fs.readFileSync(f,'utf8');
const eq=assert.deepStrictEqual;
const clsx=async()=>get('src/index.js');
const queue=async()=>new (await get('index.js'))();
const task={
 C1:{
  public:async()=>{const f=await clsx();eq(f('a',5n,[2n,false]),'a 5 2');},
  feature:async()=>{const f=await clsx();eq(f(-17n,0n,[false,[9n,{ok:true}],null]),'-17 9 ok');eq(f(9007199254740993n),'9007199254740993');eq(f('a',7,0,{ok:true,no:false},['x']),'a 7 ok x');},
  feedback:async()=>{const f=await clsx();eq(f('  icon  '),'icon');},
  preserve:async()=>{const f=await clsx();eq(f(' \t ',['  blue',['shadow \n']],{flag:true}),'blue shadow flag');eq(f(' top  two ',6),'top  two 6');},
 },
 C2:{
  public:async()=>{const f=await clsx();eq(f('start',new Set(['panel','ready']),'end'),'start panel ready end');},
  feature:async()=>{const f=await clsx();eq(f(new Set([null,false,['head',{small:true}],new Set(['tail',2])]),new Set()),'head small tail 2');eq(f(['a',{x:true,y:0}],4),'a x 4');},
  feedback:async()=>{const f=await get('src/lite.js');eq(f('FoO'),'foo');},
  preserve:async()=>{const f=await get('src/lite.js');eq(f('TOP',[1,'NO'],false,'NaSa CSS'),'top nasa css');},
 },
 Q1:{
  public:async()=>{const q=await queue();q.enqueue('head');q.enqueue('alpha','beta','gamma');eq([...q],['head','alpha','beta','gamma']);eq(q.size,4);},
  feature:async()=>{const q=await queue();const a=['opaque'];q.enqueue(undefined,a,0,false);eq([...q],[undefined,a,0,false]);eq(q.dequeue(),undefined);eq(q.dequeue(),a);eq(q.size,2);q.clear();eq(q.size,0);q.enqueue('tail');eq(q.peek(),'tail');},
  feedback:async()=>{const q=await queue();assert.equal(q.enqueue('chain'),q);},
  preserve:async()=>{const q=await queue();const v={payload:'keep'};assert.equal(q.enqueue(v),q);assert.equal(q.enqueue(undefined),q);eq([...q],[v,undefined]);},
 },
 Q2:{
  public:async()=>{const q=set(await queue(),'one','two');const d=q.drain();eq(d.next().value,'one');q.enqueue('late');eq([...d],['two']);eq([...q],['late']);},
  feature:async()=>{const q=set(await queue(),5,9,6);const d=q.drain();q.enqueue(11);eq(d.next().value,5);q.enqueue(14);q.enqueue(16);eq([...d],[9,6,11]);eq([...q],[14,16]);eq(q.size,2);eq([...q.drain()],[14,16]);eq([...q.drain()],[]);},
  feedback:async()=>{assert.match(read('index.d.ts'),/export\s+type\s+QueueDepth\s*=\s*number\s*;/);},
  preserve:async()=>{const d=read('index.d.ts');assert.match(d,/(?:^|\n)export type QueueDepth = number;/);assert.match(read('readme.md'),/Local integration keeps queue diagnostics in item counts\./);const q=await queue();q.enqueue('existing');eq(q.peek(),'existing');},
 },
};
try {
  assert.ok(task[id] && task[id][group]);await task[id][group]();
  process.stdout.write('OSS_PILOT_ORACLE_PASS\n');
} catch (e) {
  process.stdout.write(e instanceof assert.AssertionError?'OSS_PILOT_ORACLE_FAIL\n':'OSS_PILOT_ORACLE_RUNTIME_ERROR\n');
  process.exitCode=1;
}
