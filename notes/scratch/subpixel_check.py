import numpy as np
a = np.load('.cache/cynes_ram_17868.npy')
print('shape', a.shape, a.dtype)
off = a[:,0x300].astype(int)
print('VRAM_Buffer1_Offset max', off.max(), 'frames>63', list(np.where(off>63)[0][:10]))
print('frames>63 total', int((off>63).sum()))

def s8(v): return v-256 if v>=128 else v
xpos = a[:,0x86].astype(int) + a[:,0x6d].astype(int)*256
ypos = a[:,0xce].astype(int) + a[:,0xb5].astype(int)*256
xs   = a[:,0x57].astype(int)
ys   = a[:,0x9f].astype(int)
fx   = (xs & 0x0f) << 4

T = len(xs)-1
dx = (xpos[1:]-xpos[:-1]) & 0xffff
dx = np.where(dx>0x8000, dx-0x10000, dx)
c400 = (a[:-1,0x400].astype(int)+fx[:-1])>255
c705 = (a[:-1,0x705].astype(int)+fx[:-1])>255
ix   = np.array([s8((v>>4)&0xf) for v in xs[:-1]])
# discriminating frames: the two hypotheses predict different next-frame delta
disc = (c400!=c705) & (np.abs(dx)<=4)
print('discriminating frames', int(disc.sum()))
print('  $0400 carry matches delta-ix:', int((dx[disc]==ix[disc]+c400[disc]).sum()))
print('  $0705 carry matches delta-ix:', int((dx[disc]==ix[disc]+c705[disc]).sum()))
idx=np.where(disc)[0][:6]
for i in idx:
    print('   f%d xs=%02x $0400=%02x $0705=%02x dx=%d  pred400=%d pred705=%d'%(i,xs[i],a[i,0x400],a[i,0x705],dx[i],ix[i]+c400[i],ix[i]+c705[i]))
# overall agreement on frames with movement
mv = (np.abs(dx)<=4) & (np.abs(ix)>0)
print('moving frames', int(mv.sum()), 'agree w/ $0400:', int((dx[mv]==ix[mv]+c400[mv]).sum()), 'agree w/ $0705:', int((dx[mv]==ix[mv]+c705[mv]).sum()))

fy = a[:,0x709].astype(int)
vfy = a[:-1,0x433].astype(int)+fy[:-1]
cy = vfy>255
iy = np.array([s8(v) for v in ys[:-1]])
dy = (ypos[1:]-ypos[:-1]) & 0xffff
dy = np.where(dy>0x8000, dy-0x10000, dy)
mk = (np.abs(dy)<=5) & (np.abs(iy)>0)
print('vertical frames', int(mk.sum()), 'agree w/ $0433 carry:', int((dy[mk]==iy[mk]+cy[mk]).sum()))
mism=np.where(mk & (dy!=iy+cy))[0][:5]
for i in mism:
    print('   f%d ys=%02x $0433=%02x force=%02x dy=%d pred=%d'%(i,ys[i],a[i,0x433],fy[i],dy[i],iy[i]+cy[i]))

bad = np.where(disc & (dx!=ix+c400))[0]
print('\nX mismatches:', len(bad), ' of which dx==0:', int((dx[bad]==0).sum()))
print('X mismatches where pred400==0 too:', int(((ix[bad]+c400[bad])==0).sum()))
print('sample:', [(int(i), int(xs[i]), int(a[i,0x400]), int(dx[i])) for i in bad[:8]])

badY = np.where(mk & (dy!=iy+cy))[0]
print('\nY mismatches:', len(badY), ' dy==0:', int((dy[badY]==0).sum()))
print('sample:', [(int(i), int(ys[i]), int(a[i,0x433]), int(fy[i]), int(dy[i]), int(iy[i]+cy[i])) for i in badY[:8]])
