"""Draws assets/zeros-{light,dark}.png. Needs numpy and matplotlib. Run from the repo root."""
import numpy as np
import matplotlib
from numpy.polynomial import polynomial as P
d=14
zm1=P.polypow([-1,1],d)          # (z-1)^d
zd1=[0]*(d-1)+[1]                 # z^(d-1)
G=P.polyadd(P.polysub(P.polymul(zm1,zd1),P.polymul([1,1],zd1)),zm1)
r=P.polyroots(G)
lens=r[(abs(r)<1)&(abs(r-1)<1)]
for z in sorted(lens,key=lambda z:z.imag): print(f"{z.real:.6f} {z.imag:+.6f}")
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
allr=r
lens=lens[np.argsort(lens.imag)]
a,p,b,c=lens[0],lens[1],lens[2],lens[8]
THEMES={"light":dict(bg="#ffffff",ink="#1f2328",mute="#8c959f",grid="#d0d7de",acc="#0f766e",hot="#cf222e",fill="#0f766e"),
        "dark":dict(bg="#0d1117",ink="#e6edf3",mute="#7d8590",grid="#30363d",acc="#2dd4bf",hot="#ff7b72",fill="#2dd4bf")}
for name,t in THEMES.items():
    plt.rcParams.update({"font.family":"DejaVu Sans","font.size":13})
    fig=plt.figure(figsize=(16,5.6),dpi=110,facecolor=t["bg"])
    # left: full zero set + lens
    ax=fig.add_axes([0.03,0.1,0.30,0.8]); ax.set_facecolor(t["bg"])
    th=np.linspace(0,2*np.pi,400)
    ax.plot(np.cos(th),np.sin(th),color=t["grid"],lw=1.2); ax.plot(1+np.cos(th),np.sin(th),color=t["grid"],lw=1.2)
    out=allr[~np.isin(allr,lens)]
    ax.scatter(out.real,out.imag,s=22,color=t["mute"],zorder=3)
    ax.scatter(lens.real,lens.imag,s=30,color=t["acc"],zorder=4)
    ax.scatter([p.real],[p.imag],s=60,color=t["hot"],zorder=5)
    ax.set_xlim(-1.15,2.15); ax.set_ylim(-1.25,1.25); ax.set_aspect("equal"); ax.axis("off")
    ax.text(0.5,-1.22,"zeros of G(14; z)",ha="center",color=t["mute"],fontsize=12)
    # right: horizontally stretched lens zeros
    ax2=fig.add_axes([0.40,0.12,0.57,0.76]); ax2.set_facecolor(t["bg"])
    ax2.add_patch(Polygon([[a.imag,a.real],[b.imag,b.real],[c.imag,c.real]],closed=True,facecolor=t["fill"],alpha=0.10,edgecolor="none"))
    ax2.plot([a.imag,b.imag,c.imag,a.imag],[a.real,b.real,c.real,a.real],color=t["acc"],lw=1.4,zorder=2)
    ax2.plot(lens.imag,lens.real,color=t["mute"],lw=1,ls=":",zorder=2)
    ax2.scatter(lens.imag,lens.real,s=55,color=t["acc"],zorder=4)
    ax2.scatter([p.imag],[p.real],s=110,color=t["hot"],zorder=5)
    for z,l,dy in ((a,"a",-22),(b,"b",12),(c,"c",-22)):
        ax2.annotate(l,(z.imag,z.real),xytext=(-12 if l=="b" else 0,dy),textcoords="offset points",ha="center",color=t["ink"],fontsize=14)
    ax2.annotate("this zero lies strictly inside triangle abc,\nso the zero curve is not convex from the left",
        (p.imag,p.real),xytext=(-0.30,0.4703),color=t["hot"],fontsize=13,
        arrowprops=dict(arrowstyle="-",color=t["hot"],lw=1))
    for s in ax2.spines.values(): s.set_visible(False)
    ax2.tick_params(colors=t["mute"],length=0); ax2.set_yticks([0.469,0.474,0.479])
    ax2.set_xticks([-0.6,-0.3,0,0.3,0.6]); ax2.grid(color=t["grid"],lw=0.6)
    ax2.set_xlabel("Im z",color=t["mute"]); ax2.set_ylabel("Re z  (stretched ~60x)",color=t["mute"])
    ax2.set_xlim(-0.72,0.72); ax2.set_ylim(0.4675,0.4815)
    fig.savefig(f"assets/zeros-{name}.png",facecolor=t["bg"]); plt.close(fig)
