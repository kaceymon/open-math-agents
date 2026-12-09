#!/usr/bin/env python3
"""Complete enumeration of the facet classes of the (3,3,4,2) bipartite Bell polytope.

Alice: 3 settings x 4 outcomes, Bob: 3 settings x 2 outcomes; local polytope = conv of the 512
deterministic behaviours (f,g); classes up to relabelling of each party's settings and of the outcomes
of each setting (no party exchange). See README.md for the proof that the search below is exhaustive.

Stages (all exact: fractions.Fraction, Python integers, or numpy int64 modulo a prime where only a
lower bound on a rank is used):
 1. For every orbit representative T of subsets of Bob's 8 strategies (cube vertices) under the 48
    symmetries of Bob, enumerate every family of at most 4 "cells" (subsets of T of affine rank 4)
    that covers T and is pairwise compatible (no circuit witnesses an improper intersection).
 2. Group families by the linear space Im(F) of functions on T that are affine on every cell.
 3. For each multiset of three spaces whose sum-zero solution space has dimension 9 (one ray modulo
    the 8-dimensional gauge), take the ray, both signs, every family realising it strictly, every
    assignment of Alice's 4 outcomes to the cells, and keep it if it is strictly positive off T.
    Every facet other than positivity arises this way (README, Lemma 1-3).
 4. Map every candidate by the listed relabelling to one of 158 class representatives (certificate
    below); add positivity; check that all 159 representatives are facets (rank 39 of the tight
    vertices) and pairwise inequivalent (a relabelling-invariant colour refinement differs).
Prints {"interval": ["159", "159"]} on the last line if everything checks.
"""
import itertools, sys, time, zlib, base64
from fractions import Fraction as Fr
from math import gcd
import numpy as np

t0 = time.time()
def log(*a):
    print(*a, '[%.1fs]' % (time.time() - t0), file=sys.stderr, flush=True)

Q = [((g >> 2) & 1, (g >> 1) & 1, g & 1) for g in range(8)]   # Bob's deterministic strategies g=(g0,g1,g2)
def aff(g): return (1,) + Q[g]
def pts(m): return [g for g in range(8) if m >> g & 1]

def rref(rows, n):
    M = [list(r) for r in rows]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; pv = M[r][c]; M[r] = [Fr(x) / pv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == len(M): break
    return M[:r], piv

def nullspace(rows, n):
    R, piv = rref(rows, n) if rows else ([], [])
    out = []
    for f in [c for c in range(n) if c not in piv]:
        v = [Fr(0)] * n; v[f] = Fr(1)
        for i, c in enumerate(piv): v[c] = -R[i][f]
        out.append(v)
    return out

def rank(rows, n): return len(rref(rows, n)[0]) if rows else 0

PM = 2 ** 61 - 1
def rank_mod(rows):  # rank modulo a prime: a lower bound on the rational rank
    M = [[x % PM for x in r] for r in rows]; r = 0; n = len(M[0]) if M else 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; inv = pow(M[r][c], PM - 2, PM); M[r] = [x * inv % PM for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % PM for a, b in zip(M[i], M[r])]
        r += 1
    return r

def intvec(v):
    L = 1
    for x in v: L = L * x.denominator // gcd(L, x.denominator)
    return [int(x * L) for x in v]

# circuits (minimal affine dependencies) of the 8 cube vertices, as (positive part, negative part)
CIRC = []
for r in range(2, 6):
    for S in itertools.combinations(range(8), r):
        ns = nullspace([[aff(g)[k] for g in S] for k in range(4)], len(S))
        if len(ns) == 1 and all(x != 0 for x in ns[0]):
            CIRC.append((sum(1 << g for g, x in zip(S, ns[0]) if x > 0), sum(1 << g for g, x in zip(S, ns[0]) if x < 0)))

def incompatible(M, N):
    # Lemma 3: a circuit C+ in M, C- in N with a point outside the other cell forbids M, N in one family
    for cp, cm in CIRC:
        for a, b in ((cp, cm), (cm, cp)):
            if a & M == a and b & N == b and not (a & N == a and b & M == b): return True
    return False

B3 = [(p, fl) for p in itertools.permutations(range(3)) for fl in range(8)]
def actQ(el, g):
    p, fl = el; c = Q[g]; n = [0] * 3
    for y in range(3): n[p[y]] = c[y] ^ ((fl >> (2 - y)) & 1)
    return n[0] * 4 + n[1] * 2 + n[2]

def ev(c, g): a = aff(g); return c[0] * a[0] + c[1] * a[1] + c[2] * a[2] + c[3] * a[3]

def interp(M, phi):  # the affine function equal to phi on the (affine rank 4) cell M
    S = pts(M)
    for c4 in itertools.combinations(S, 4):
        if rank([aff(g) for g in c4], 4) == 4: break
    R, _ = rref([list(aff(g)) + [phi[g]] for g in c4], 5)
    l = [R[i][4] for i in range(4)]
    assert all(ev(l, g) == phi[g] for g in S)   # phi is affine on M
    return l

COMPS = {k: [c for c in itertools.product(range(1, 5), repeat=k) if sum(c) == 4] for k in range(1, 5)}

def candidates():
    reps = []; seen = set()
    for T in range(256):
        if bin(T).count('1') < 5 or rank([aff(g) for g in pts(T)], 4) < 4 or T in seen: continue
        orb = {sum(1 << actQ(el, g) for g in pts(T)) for el in B3}; seen |= orb; reps.append(T)
    assert len(seen) == sum(1 for T in range(256) if bin(T).count('1') >= 5 and rank([aff(g) for g in pts(T)], 4) == 4)
    cands = []
    for T in reps:
        P = pts(T); n = len(P); idx = {g: i for i, g in enumerate(P)}
        cells = [sum(1 << g for g in S) for r in range(4, n + 1) for S in itertools.combinations(P, r)
                 if rank([aff(g) for g in S], 4) == 4]
        C = len(cells)
        comp = [[not incompatible(cells[i], cells[j]) for j in range(C)] for i in range(C)]
        fams = []
        def ext(f, u):
            if u == T: fams.append(f)
            if len(f) == 4: return
            for j in range(f[-1] + 1, C):
                if all(comp[i][j] for i in f): ext(f + (j,), u | cells[j])
        for i in range(C): ext((i,), cells[i])
        cons = {}
        for M in cells:
            S = pts(M); rows = []
            for v in nullspace([[aff(g)[k] for g in S] for k in range(4)], len(S)):
                row = [Fr(0)] * n
                for g, cv in zip(S, v): row[idx[g]] = cv
                rows.append(row)
            cons[M] = rows
        groups = {}
        for f in fams:
            fam = tuple(cells[i] for i in f)
            rows = [r for M in fam for r in cons[M]]
            basis = nullspace(rows, n) if rows else [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
            R, _ = rref(basis, n); key = tuple(tuple(r) for r in R)
            groups.setdefault(key, []).append(fam)
        keys = list(groups); K = len(keys)
        ib = [[intvec(r) for r in k] for k in keys]
        base4 = next(c4 for c4 in itertools.combinations(P, 4) if rank([aff(g) for g in c4], 4) == 4)
        good = 0
        for i, j, k in itertools.combinations_with_replacement(range(K), 3):
            D = len(ib[i]) + len(ib[j]) + len(ib[k])
            if D - rank_mod(ib[i] + ib[j] + ib[k]) < 9: continue   # exact solution space has dim < 9
            Bs = [keys[i], keys[j], keys[k]]
            cols = [(x, b) for x in range(3) for b in Bs[x]]
            rows = [[b[gi] for x, b in cols] for gi in range(n)]
            for x in (0, 1):
                for g in base4: rows.append([b[idx[g]] if xx == x else Fr(0) for xx, b in cols])
            ns = nullspace(rows, len(cols))
            if len(ns) != 1: continue
            good += 1
            t = ns[0]
            phis = [[Fr(0)] * n for _ in range(3)]
            for (x, b), tv in zip(cols, t):
                for gi in range(n): phis[x][gi] += tv * b[gi]
            for sgn in (1, -1):
                ph = [{g: sgn * phis[x][idx[g]] for g in P} for x in range(3)]
                opts = []
                for x, kk in enumerate(Bs):
                    ox = []
                    for fam in groups[kk]:
                        ells = [interp(M, ph[x]) for M in fam]
                        if all(ev(c, g) > ph[x][g] for M, c in zip(fam, ells) for g in P if not M >> g & 1): ox.append(ells)
                    opts.append(ox)
                for choice in itertools.product(*opts):
                    if any(sum(min(ev(c, g) for c in ells) for ells in choice) <= 0 for g in range(8) if not T >> g & 1): continue
                    for mult in itertools.product(*[COMPS[len(e)] for e in choice]):
                        pieces = [[c for c, mm in zip(ells, m) for _ in range(mm)] for ells, m in zip(choice, mult)]
                        cands.append(pieces)
        log('T=%d |T|=%d cells=%d families=%d spaces=%d rays=%d candidates so far=%d' % (T, n, C, len(fams), K, good, len(cands)))
    return cands

def slack(pieces):
    # vertex index ((f0*4+f1)*4+f2)*8+g ; value sum_x ell_{x,f_x}(g), scaled to a primitive integer vector
    vals = [[ev(c, g) for g in range(8)] for pc in pieces for c in pc]
    sl = [vals[a][g] + vals[4 + b][g] + vals[8 + c][g] for a in range(4) for b in range(4) for c in range(4) for g in range(8)]
    L = 1
    for v in sl: L = L * v.denominator // gcd(L, v.denominator)
    iv = [int(v * L) for v in sl]; gg = 0
    for v in iv: gg = gcd(gg, v)
    return [v // gg for v in iv]

P3 = list(itertools.permutations(range(3))); P4 = list(itertools.permutations(range(4)))
INV4 = [[p.index(j) for j in range(4)] for p in P4]
def relabel(s, el):
    """The function s o h^{-1} for the relabelling h = el = (sx, o0, o1, o2, sy, flips)."""
    sx, o0, o1, o2, sy, fl = el; os_ = (o0, o1, o2); out = [0] * 512
    for nn in range(512):
        fp = (nn >> 7, (nn >> 5) & 3, (nn >> 3) & 3); gp = ((nn >> 2) & 1, (nn >> 1) & 1, nn & 1)
        f = [INV4[os_[x]][fp[P3[sx][x]]] for x in range(3)]
        g = [gp[P3[sy][y]] ^ ((fl >> (2 - y)) & 1) for y in range(3)]
        out[nn] = s[((f[0] * 4 + f[1]) * 4 + f[2]) * 8 + g[0] * 4 + g[1] * 2 + g[2]]
    return out

def cg_vertex(i):  # Collins-Gisin coordinates (with leading 1) of vertex i: 40 entries
    f = (i >> 7, (i >> 5) & 3, (i >> 3) & 3); g = ((i >> 2) & 1, (i >> 1) & 1, i & 1)
    v = [1] + [int(f[x] == a) for x in range(3) for a in range(3)] + [int(g[y] == 0) for y in range(3)]
    v += [int(f[x] == a and g[y] == 0) for x in range(3) for a in range(3) for y in range(3)]
    return v
CGV = np.array([cg_vertex(i) for i in range(512)], dtype=np.int64)
def rank_np_mod(A, p=1000000007):  # rank modulo p (lower bound on the rational rank)
    A = (A % p).astype(np.int64); r = 0; rows, cols = A.shape
    for c in range(cols):
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0: continue
        piv = r + nz[0]; A[[r, piv]] = A[[piv, r]]
        A[r] = A[r] * pow(int(A[r, c]), p - 2, p) % p
        f = A[:, c].copy(); f[r] = 0
        A = (A - np.outer(f, A[r]) % p) % p
        r += 1
        if r == rows: break
    return r

NA = []; NB = []
for i in range(512):
    f = [i >> 7, (i >> 5) & 3, (i >> 3) & 3]; g = i & 7
    NA.append([((f2[0] * 4 + f2[1]) * 4 + f2[2]) * 8 + g for x in range(3) for a in range(4) if a != f[x]
               for f2 in [f[:x] + [a] + f[x + 1:]]])
    NB.append([((f[0] * 4 + f[1]) * 4 + f[2]) * 8 + (g ^ (1 << (2 - y))) for y in range(3)])
def invariant(s):
    # multiset over vertices of (slack, slacks of the 9 vertices differing in one Alice output, of the 3 differing in one Bob output);
    # every relabelling preserves both neighbour relations, so equivalent facets have equal invariants
    return sorted((s[i], tuple(sorted(s[j] for j in NA[i])), tuple(sorted(s[j] for j in NB[i]))) for i in range(512))

CERT = 'c-nnkYmzl52;I>95X64exBq=*uDp+PQ<YTGj9h7H6pskwhkw}r89(>Gp#-{q==q^v0{xQp&-5d|&ukpz98(FeGe|U02KzhR&cJ^&yuW{3zmMzFA(;@IgpWx4Gk*zJw%9$~KPpd%^e7>Ec#XkDvcIQD_umXI5{=*g(bguDQ&K3RY_mI|&wG9dAr?)gL^mYH<AQmMl+1tS;0f8*?|**(<|@2`;yPUae*e$g{BrI#_iuk63I*4rlsA}OW1?WPCN5q6%)#{T-hT<a2kI(A=ad{erfj3%*na7&3>{CU#4xZ#6XUTK<vZgqJU(>%`Lf<Bni7g+SG3ShZhfZUcsAh;hBq20gZ^E=6wY5jhS25@r9H~e{56j01geDn8teCY*t4mB{^KOjCd?pgJqC+vAscK#^9TI#(}t;t^d^BSAw*jCtRLks;r{$06_K7Gm`Kj@`H`6oT!y<p(r$SdnSQMzDAXt+)vw7aA;j7$_)tPFnn5wag3BfICLs&M^Q9(n=@|0IB%DBvpd9qES2ZgRmfI|tgXam#?u&!Vv`En;e)jIqKD;?-{P~uQLX8rG#zUEM(3q`B3>wd%*q{ZM51KcLPmJOD)Ap^Ry+NQ#NWs>R&DSp19RyOs<Al$5QCLDKYw-K;EI(k6^YaeBa%&HJq00|wPbgxPWsko~nOj>vsGk{fQZ5vqR!&(uKJp>#1##-@4kzTC?}W9b+Z;_cI%FFz+iOq1>hGd`rsgi%aLTKSk<W9LjGW+-4JYXI^<fy{EZD1**<W9U!r{<YS?Mi&CP*dNy#Dz}u76kaC$5i0x<g?so1#;{@epO3&BWm{_!!5;u5wB9DXxEaxD3Yd#Kf))Z#W$$mUU4U#~E|Ky}N|pVR{Ug!C3eYsqC{@CPVQkR7w=;Rl8g+L2)Nc%0s4C4R@*YFiimWK$e+zeD>RZOvqc8+Tu2<PS|yFxlWj}jp}5DBWOG;7Hng=qJ@s}U00SZTpGE__S({tvT^v2KFTwec^w3nbTL)5bO=qf$G&ry?2QI0*;5ynE!q8-WUo7BzXYCPe=ZpRC72oHaxv8YOs@M6x!j$&x;>H^XxQV&fXU2_&4QafP9uap@-N{Ef^u|woK6XQ{O}M3MVXpC?wO^0`5(EeJ^uQ$-5x&-)gC_#)gC_#-5$4ZTJ3Sad$q@9LWDh%iHTCZIatje$)rS~-ZE6p9?7LVWO{R;x;@fikHhWJD0}J#dz|Wr7km8ZgefSdlWLFC32u*@<w^&73)k$C&>qKOk964M9_4C}pFwE$_)$!=$1Pg1$1Pd0$F2QlkA(I(&>qKOk6SSQOR%y)HhY{dD9V-V<D9Yg8M=PvZh5GaQT8Z%8BaqPx^S(qgiiQykp5)IxVu>XQ4Vz`R_r+TpD&#wd|-YX-2HR<ZSw@>Rl;3ig3a{SFYZH;QG7}JmE8DSi~Qg=VS7<NVD~@qPbFlN8DE@jFh$}6dzCQr<1wa!AXrD2F<s6i1p%-Y`NeHQe1fk&+qdz=T0P?f(^1=!y*X%t%Z}uB^HRd496n+q{xv=RcYC(>{<XdPaini$C`Dp7x&t0<39ev{aTM@IIc8mfE11(6azESKukLp>>_$6C-RKTD!5r(MfH%tV)TOtAIh`Ryx_kQq=J--wpc?~O65g?Wd4f4UwgtN}ri6D8%mJPdt)M%~l3<Sewh7(5N+{@#ZgdmMah^nOj3==jWl10hSUz)N{ZZ#AFpi@u)Lr`q>=?e1Fpi@i1+_7z1a=U{0iOKC7+3<vanY{kMps<N1dDarIo{?-7hJ~}0><eKDbo!w&f#~(lP(NtiMldKg;mw{2uoCsnJ{T#h?S>UrY$|a{e>Ras+KsC5R2}ME>|&4?IJ8uyGX-Rk&0z%`@6R<cIWQUsFpYiC8R2Lmp)Y3rn#G8iPlltoq4FmG>wIUCGGC>8A>xvZWPlYRl75uVw%Pime^V1xmYH*-|!a2?)*zRocao}s{bSvP&L;E{Q9&+^KH`Z%(t27)~6*J%T+9q)Pw8}bU|2Eu(wzusRPwr=tNj6Lv;kZ1Dyb?el8u6xVt6JwkE3W3LbDYOPqC0Yz(hYSj`gKnyBqBToc##HBo1{w}TOPx5Qc3MD3zlBKI{C)<m1H=vWiS|E!6&SV@N?Zm`7J)<o;5S|Y<DiEE;<R7;$?B`TI!DW=2OEph5jrC8$B9YWYuWr^oziS;+UMYqIJR=_{kL|d%nINIQjc-_qsS6=~bNt_+<x|=1gwgh@F>+70mg1xvV-rv^5#_+;Xh(k;Ds6#)O6B}%nc!4EeXo(kE;?*tj0!zHm60dHF7h2+lmUw|BUTBFITH@6$@d8V{&=Rk1iPvF?*I|hlTH<wB;&oW!1(tZBC0>UmUSNqATB015C}@d{mMDiM3Roh8CGug30+z^!C0>UmUTBHeVTspai5FPng_d|7mUw|BUTBFITH*zkc%da;Xo*+1#0xC(LQA~5CF1dc#PI>y3Df6zsU9EDaeVOE66o=PpUV%Yn47)N73=YVIDu?yHk|MpbTJED>EC2d5sz(g>q&7vKCrR6`UbY1C)h_kdOSiuEC>TjxN^1Q0~1VeqL}rdxE>!ELxCri;i(73?fAgoy`YmORsxuCd{Cr%%Y@2ZsDvwvP;dF%Z;&bB$|}>_r-&v}fh&E1&%=UO2?f90hh_z=^bekT6iPczFpUIQ={#2pE2*amrue%;M_ZD&Ku6rsOO=c(aKvy@VBJix-k8u`u(t)5l(PhrE1}9N*KR(y7zMgiu@b1PV!idSg+ZzSDyvlW;NWgTHK6iyc-nwU2B4BZ6GjCp8G%X$pi=ZFW4hQ~6rfT%P`UryfJ#1q%H5^{m7CCjN<M%}MxfGuB|jxbpppTo<O8VW1E}1A8x^SBga%ad0aP*qmG&$7H8BE}3_v9#P$>vhvP<^npf#XU5U3OYD%qtnpi%&+lnzu19!rT${IOc^(2Q~{MLRyE0F}!Ku~d&8rjqkKY2ZeIDwk7YtsWXjlJmTVzKkC0Qjewfi<V=lxdT&*KPWqJC6{X6u`zipH8otM97~A?l;mp78o83kQqzQJ(JuUlRBsMeJC+iY5`}upP_<(zaVZa(-W;fYEG5UW)MrNM$5Py9deccimKwUN%9)-tY$J_tIl%$Jq0u8T6_J9M<ycDaSc=uhEXPuE97~A?t)v;SM#toCz(PjS_Lhc}#H>0rY9+Aeshi4jEG2j>6_UMm(Au$-X!Oh<f)&TB9ZM}26y^HjcTGDL4!>*kbK?!GEQBkY-!<B~@o`M-xLxzRMn5>lV`39b5VS0QS3f2;hURyTc5aNv#QyHh?;8E!7><dHRBr)yxeL|&u33+T0~hTwHNR`NQ{jXwn@HX7n&@{;^t;vvNo;->`H^rr)?3~0>W9S6bG1{w)%-3vBzDoN-!;MS+LATDYr=`Jbu$4;tbP~uBjG?2>sf5~yC(QuOC#vISk3R6?L0UU(Joc>yQm%rJH!3`fOw+cHNo$ipN(1dyQZJ_y5Cg^j$2i~Yl7dk^1%4@KR3T?>gjKp*eCj3^YFVi(~BVq&F`A%cUg;m$Wi^SdH7vZ4_V9Cw$Sfdhu^iC7JhHd?^@`0S&JT$Q2nm`T>Y-)qP=C*s^2xy?^-U`8_VTte%A!QYq?Ob&-<(TU8{xXxl0somMsi*o}bO{vbE<zziWN>yWE+e!|xhj{VrEpo#(kZV&HcfL!0NhIb!H{`MbAyp1UUoepiv|Eu+O<s5Z~9>StN|8)Rzp{AzBNj}&*2`aHjUp7&3AYB+Ju^YfVJrTbX^CgZEu<vbU9UF)mY<)XdK^7=eKk9mH9i)Fq|ndiIDm7&6QM>Oj^Pu=ILa=m55ZV;=@^Q$>n{_+e`)p=g3hvf`+6H08V)8OIH23%ep&d28U-J(3NVV`SoEK16yl+nTD{roF}==?y+^7h{>kK8Bi-yfI&$uB{I!JWj>#|(=7tRP{vdH(lDE_l})o}WHr|8l%7Y~=cP4I~&C8FF3h1pU!#!gHVDe}7^1(Y!8rZt>HbgIn0hrF~SwdO)i6f)wKqsXi+5w^&VO*VQ#B|D!?wNcb<Eep8`h{#DIIMTZV^t-e&tMTtd2rxKm#K`qX&S~SU0&t*jZR-<*2iawNd>d|=!H9Nj4(ueH%L$JRz=`SK(vv+s9e!G0C+x3YcE^SPz7xjPJ#6J9IUwFQC#UCNo<JW(5rpgA&a8q}=e!Jk}*L=h(O;oIVqUvu!)t5HLq|Q$WcH2cH7cBm6axK$P%5|Y!*`&x-yO92qvp*8F<{!HnX97`c9#gy?cYVCEw?n2r#rtzi@xc*OyeJy5qRr#++BU^6h2Gew`1YISk#ps@_Oq<~yNMvdCkzg;W>8EDL4r;3Pq19@u6KXFs9}yAhVD{avp>gFky5=uv5=>M1o6Q$7M~k@G=1`j(S1NFxAKr`z_ZU2Ayv#JA;d&N15eo}h8UTvYf%12gBxybS}siAROnw8qYm%Cbf^SlS)j!ERf#6qMSqOnH!XTE532F{szzf;MVBw(Z$0{uJ%4;|-xTS+5Nh)JqDg;y>6*2v)uDNg$#>6Cqs+dWuz75TA1>BCK-WIQC&5;UVDW`yc;tJw(D$&ZHRbZTH{{9|+K12HDV7952P<1xAA}sbjD%3xpfEI{_$N`ikrQwis%rg~uH+l$6ki}xrVC_>1{Q?b=J<~c@+Rd{%F`qI`z*h=&~29AlrqbcKfig^u+H-Fo8__1^1FSV<#!W7LYw8c5OtQ{QV0_2EWcSUc-Ol>w^@FBFkCMyNSo#N542f+cTs2g?Vt=K)LDKT(dwgFXZiga4@gyK`7PCe=QhjlF6u15`<O^*vHVhJ`Tdhu*P#552F;ymvwSdpQ=xxZj5@sk(xK1t!?j$MIKL{<{Zjg4{Jv??dwEce*H<+fOP%H8OZZ!lK4i}ypW8P@dM|{UyuN7C-(I?A+bq8u)LDK{$aR+AJav}eQ`-oFN%eyA+bq9Z)LFi-1I>X>x!NqxZ5_})+AP1ts<ZqilvzG};>J;C`90;*9}G>XI?Hog2Z~Tt>$h|z-!P}NS$@lOflOtV-!ko4>?yzC1onl)2(eXo0!P(rT~4sKC<KG`?>EnIM?PnJd-mq|#oSNX)!Pq5tm6m{F012H-in>WqUzW=e30~|_=o)5z}wq7!Ts+U8kA@7HvN0Z;`ZdD;8iFJc>g}LLj=z933&OuR<al+SR{AN`*}IU<qW>9w)T;Z!5Qw7j$t!APB4x)(lHpzJ0kglHhBpN4DbF<Cs;49^jCjvQVqG@OJ6kPdT%Ef$5TO>O?e~ng5j%U929~frold<))5UDV;VZhSMn?)1j}Uv=eP^{p%lY<Q<4`5G`cE@9G&!Dh`;Fa_q*<@b6wtFb!jX`bw19crq)<Zo6aPt&G}86&T*qQudmuPma06aZBj+Sbn6ji>ND8pp-=v%&)~UGpX-}GgC*2w!W9j>aG_CW3I&EnscDpGmMkVp5vK%?WWE$_vJR%pbDad!mDx|U$v(7vbO}^xpP&#@{1Xkd%zNVTV_v%Vload9Pge?4q&xARY629!UpRegb@4nGOJNdZQmvJaE+d3+PH@?7$FQ8^u_-({af0{pdIP`FF@Pfo%JF<&U*eqN{!HOc&~x_Zqd(DvCet~FpJE!r@Ka1{KkO89FEso^wS)chwF7a2cJPj$5$okr!=gB7_vy-x-d|rPKEL{UAMfSQ7Ar9HCHy4%oxT0X2s;B&XCRR2WB(}B3qn18px(O=)W@#tNWIeAf98tLK-`D+{oy`P&;Glggxz~)ST56Mxj-gYRxn7HiBTp31{$3~BZwS3_JNWR$_GkZC>yA%y&JW6b!7-@Z=&|NGnl6rLcJQ|Rb{f{#gOTSfx1w6{WE_j4iuyE=u{q6nI1KRD_?sraQ;D=@~Di{o>}WSi4p9zxwlv4Rfes+WFQM#ra1Qa%wkTlk(%RY`h^akyg}s_!(N7$pRRHu)ZsqUt~%tdbd_zyiGj;DB1FSw8y=(KvNgNivNgM9m`qf*s>>}~)g^b!rF|ydWt%QZbn~KY3%&qi!cTzV6Cl0!Q^rm6lhtusO{ebYzrJ4zM}KLyuB2!TGKZs|EbizhOK8(rBzM*Oc{v2;3@c(=_TS(5sEi{VyUUt{@8<+}D6^BeSmd2N{YBh0432jKhx>}b@l@PqQ{EEyB+YGi%DZ5^+<nY$?mk@M7zRtYfx#25Vlv$YAW_PbdDf)5?MVQ|xbIlHxteC&Elds~;2{2{%N<V9RObVb+T9VnRh!0?%5!br-?Zu72x@bF)uypj<!#UJt_t3%=c+!vqZ{>kebr}lG!K39SA7OksLzBe8aCllqrr5cM%NdOI!7olG)ll>?zboGE8e!J?CT`^+9Ek(exmN$=eJNv-rod6jcr7c5ll6l@FHYnL`)$I$%L%&RMuOhNz8#SB!9UVZPqsvDP&Sy$hT!aOb5J(m=u@rFm!(K!(cRhUSPM3-vxI|-;TU41p5HRTzR9|RrD2$h2EV}cfK)kG;t<DrcY0gpR`#&kDs(zFOOX~F?TJ`OwC=pVB(uUS6LfwN5f32?XTq*<qlhXKjyJj7IoPg4^ih)r;V#<d)DGOn+&&&Q#I<halXGgZkz*Po*U;7FtC{KR(aHUD?A?;<SDYL>)otzyWVw8eY$40>-|*0uC5yC?bY?J4BPd7x=@kcm_w?VBqYT089`jGrqBD(=LPzdL!a}|C;z3-D&70^87%Y}gXa3I!mT!ag+7aLd<aL#Lj!oq9q7lGD(bNVY6v+^nI%+>UZ_zpwuu^L)F?Fub;J$we{5!vB$;5_70<<i%@^;V!gj{{r@#+<3hIuxvEzY?W%wA>BPXs`bu_Ilm&-cplT%!GWp~QEkaT<!jGu)0<yA;e99)E4DCF~FCuSj|1jR($<M>nwFEsN#iVrLo&CGQStCsf=RxNWkblbn_8O85j=bwD;?t6IoGJ>{vcLQ^YG$`ytcs2T8<Ghy<w1skzZxU~3*=sy|E`;S2ZKF&>Cs)r}GyZWBXcJ}-bX)ds)$HlNd$4~tLHkX=@$U(OvA8X2K>3G<tRGJRKRyBBPBE^r!In7J*^-Pn*4dJlN8P9S{caT^u70SH<<Yk4e!JVckL2<uV12&I?s#bSqP>c0HV3`DM!q8*nyg6b^fEq?)XRg>RUd3>H}f3-I9y@pdHvRhv%KjOZ6&WT&8@<HW!lZqMSId#ccl719(9-T(Fk*_v!)TAK{1V_$vIQqGj2j=Tf0@!3&-urjr-65^!Ci7?AqDI7;y-%g4XAP+i-|r(}If_kJDb9XJkXpkJA$Q2W43XxaoIAX5_;z_c|<Dpi`Eo3$z;&$-|H&#tFe;E1@5c-=C{QD<{jH6Z0u^<%b})7W&!s{kck0lHz?%g+)qIJSt3ChoWv7Mq#n*SszJSqOJRLsi{;q*d34ZHSZspHRauIvT9nqO}T953)!&TfmA?%3QNfLv`kxDkSuPn3FIl&ErF%9Ok4XWv$(+~#C;V@$LR=_3w34Q5z6+OXarTshbnj0fCn~iU6p*O^0R(7RZ3xs#Yk}XS5>+Dz59)GR3)P-_m4DH@}WvbRZ3w>*{Ui9RB2;UuXlqg8C1!rN=8*OsFFdI0;-g*N=;>%V5EI5G&$TcOL$sa4cmy$>ilR{bg9nI&Wv4J4a-Heibj>KVs*;3YP`a=e`eIo$oKAyYRvp<tz5{vy2Z-(B<V8J-BMzFC~r~i7E(sht%}`ZzV*#U$wPeaH>+{#tG3CWY9iu$_mms@(c2i4Q0iEDIF&qF3+I@9Abtl~qz}Z0w4x@-Yp;Fj_L{@%+~3a?v9cdZg?2QTOdr0_CFVYS9}1bfaN8V2_N7)4?=}=-eW`Qi5>AVLDI!XeT*mdcj1dDpUB(E4o+e{+-Q`6Y*FYH;Y2A<_<Ew6XinzI+D&eA*;N+8VhpU!9KRm0JKLiO|{yaDMeiIsePlXaJ-1H&<-&3IkOF@bEbA|6I3DLg6_a91w?>B*f(BS(`sIJ)V<moTc;QLLOz)|7*-Jrqun^NI>I^cUk_<r+L_<nbD_u=aBy;2x>8ho!!jxWE$_k{30A$+ea1-{pAuBMp=-z$NDqrmr|OFg#(_@26UHF;Er@4NC`oA)<udN+dFoL{wRECAn+1HK;!-*@$SN7q+<Mo06|Cx6vvFje?|9Ps@>_`WMJI$B>e>Kqlmr>0`(Xz=|w;rnsG_jJPd`coHv3mv}KM(B%o_?|k&m^yqvPWXNt@I9UIz5W#ASJB~nI^cU{8>r(7-)oZ!-;V>n9|+&m0pIJ-JosTSntp}vl?T5I?w0<HdMSB05^ogs86F9WF31nnd&$GG__&um9F1oJrm~aREM+IL8FDA_ygeG;LDh_g4^Xw}=eb}LrJ!orL>Z`hMMp1|j5AQR^3VXD9(8V*D$dF!ufHgwnyE<)Qq5`uj;Thu0RvSli=wKHXQN-0hd?p~%DZSUi1u{Nym!}(g5;^1S9*Je$SVW!smqdM#&lUqN4PFI9B0#IW|=WvX6*>qWhox<GO(yF8_(8d<)NNt#)m9!s#1(uR*$ejYx=woeO{m&IrKRXeKPQjUa-sI`@0GESP8oj?goussL^h0??jC<YLprSd3n52TP143JvsZlt%!&iGTuG~MaKKL!1ygFGTt;xFKU)o*Q_Grac^0tKk3Cp#IW(KCL#uo_fJAG#`a0@1D^!Zp<o`UV1|!^&hj}dt*VHN_|{>((9D_9%o%1NBD7l`pk?lcJ_4NIXa0tgXYoKo$uHZjiNVp4JZ3pcei=$Gj*?%7l8a-~kv(PwN`4tiE`gF?hLUfJ9$R{46FW(Gtn=xFs7zu<3movEog_Ra+H^uBZ}X!Cj=al$knosfGbmBf!;TgLxUnH}+{T75A2t5Z@i!YC$82o$^3lR1Jt={Yi)A5+kt@%ux<{gUl#6#Hnu|H?_TCg8VUea0=2&P=BRqp*8cFkWrW-N*CrtKMMQbh<Kd7?Pg|`a#dW-E3*y%!e262|)zU2%`)C=*`1@;f!4-+bW|K=$;#kf_$_8_GkI*diGQG#YijE@5ZK7!@B#LNyKn<&zxW0#K|SDgp0y0d~+Ty<w7Xt?S;aMe!;Wy4ihVT!oLhO5rP@>(|?SDgp0IuTdhKhkj3dElxOan)6rQntG3UVy9Gm?W+`5m%jnt4^)Il(_0dTy+AjIssQ*fUB;KtF9AQr4v`xyw4R^ohPoUprIUFt%j>kLl(IgY@P_BG+cE8Vj4m=Ty+5Y>OwYLl}=oh4qSB}xat<N;i@Y3Thrhzz*XtMRY%8OvnN<O8?H)-t4_pK32{{dTy+MnTJl*tuF70}2w72%_qErySYwVLV7Y^0LBR54@U*6id?69GLYB-~H_RZ*%NHt#EK6c*$1J;>v*E|LO8BCLYoLUiX%-0=M^OatYL+qy6riQKMmjoIFQn_hZ})!XK>_D6gmMhw%K1BoaQs;8wS&InCo=ch0A>{R$XEtj?=ZMw2Eo?56|oEEP??{b(G5=!e2E+px?nuSfscE5!wiaXjapM|x)<{JG-qx|d0yxoJ!M^pXovFbabv|dvOe|)mcb5{@FOj<LEIPGXpBCW(1r_qqt`<ntoi#REw+KsIT8<cFb0wzX~7NdsoCu{^N!e8&E?)v6uw>V9hG=sTibhp!wiaPgae3hrXCLL2l$tIM;YSqMEJi4G(7&<ddx#1@HqUV+1vv6L@HsSd-QZ~NJTB)(N$N1=|LctRnf-njW#A3p@$@HPo^Fgh;X>TMe<7u-u`Vq5-hB8F067atm|A@H9xl;A;@iE-H999!m4a|xu7kq$~1cdm}6n(V_{wA!Yb#&D#yaQj)ip#*%nq6`>kaYCM>LSEUb(R>pB)zITlvIg>~V=D!8x;EUYV5t)eYIGwT6>djX2LvT1BmlD8?Bl<aNFG%{<fu3D*KwpELs%<rSC7J1AY`?+HiP~;F$7a*<@s<%-j+>70;63PP-%G<s{U-?tQSoztb-~2$eC6uy-wMB)B#{U%wr&fk35=u~9!u6+wKampG1oR|$e&AcK7tT@l2A^HvBn%6j++r?<F|k*)`NUNCRx#GJ>9JnE!Ji}VXbr7+(`KBhF;_9e{7|i7!2cvp#VtDC2=*%cZ`iXX^7x$vlR#Q@CkXp&Cs-^~L^RM$5b*>4Xz4prq&Epv2_e#|iSl<+2!pXgq$da_lC$`1Zw*|AyFU{BP_13?`I3@CjS^DPs9Ewg{M10rkc(zeOt9dJb;z28EDX;zoxso%aG6e^5=J5cC7r;~q_-uVz|eHFC7r;~oV|HnegDjpchmRt-JgAUbI|<EDhDl2v3$^Y^t&s&dQHhEFtn6F$tN%>mk*jZiBF8-`SLBYi}nVADj@}1?Y;_sJcxQ-h5vD)p0^T=C4{mD?mgV?QTEWTy0L%VSs#l2J^fkNh*dWBi;|){dyCkxtmyVk;#>QnEWS&&-z<-eK**XUC(QmuLBfML$a-7#s{51T2na0*^TTs-D_(Vfk{oq{%Eobrb(m~iMo565{cyhi757Q3!R*iaGKFEiz%YPe0X(xV(AwRfFGOdq)m3&~@GPbxe}&alc3oYA@;@5%kAy*m*Z3b5I@5zXod2UkW4Z{HDF36xy_$}yXjIanMPo@lqm~XedM6L)@%~GX6=qut6nTABq`$rVq1nGQ>2D!jvo|89*HaNw(i~hIr}DcHIU!<ta|=OSwTbcgU60V@eIZXav3Gg#JG&!Yg^B<6=lj4*Z^4hOv@y|II)R}qBZescTt;k^kL!ATKR(pghz7>L;OAq*uI=OR)|{X@`)=HtQ)~W=a*1UV_7W+v$23Z8e#a+tVf-W{K0Yx9kx18Arn{cTBKZ~V=jBtrGx%p_?JvLn;0$-U53v~@Cn(3e;vS-MyqDiY^cyX=6C7HR%@RU=j%$_RfX}#$U{bw#PsutN<xbKj5E7m`b!^I8&P}v#;y5UGnF>_40v2eKw-a6lMZVJsJ^<47_&K%jiu@c%d#+a>0?;JU=&B_0)!JEzzv$8cyi}d*^8Thv<4D!{t6bl7>1Ugvx_FWGO_$yY)r&2wYuDhVqRr@N)SE4z?AS%Y8#rqE47O08aTN_4S8CKH6x8Vas?q3Y9vbCu8g-sfU}%(@Mn7Q!HJQiQhu)rW)_Ei^ENPRNYn_QBEsrxL#j(xx6X=E#uAgupS0i{g>yYj8y>iHQ)$|@?2S=c6aSzD#Q*Q=s3*?d`NO}BlF<73GdgR*S9LprJBA+@*n`}VwZst$=OZu~N$R;S8gLcj{2go)@lkG7#T|CG8GlQUM<e#O9pJWf3aYWK~W3Ux>d3#S@b$u3^@#9$Q=J!-n(SfI$vJT!zux~xQujd0Rv*OAOVcUi~%f~#C=j}Yt+w$~ZA0ww=@#(mv2fIEK*7$jItlrC?FSBKRix{e>57m43q58~LZLBV6zcP)cwwKoaon4-fjdy{Fnn17g4nEUFmx#Fcz{o%#5{=GankX`vCd6II(1dKB5elC%uJH=NVhW$e;>wG!%9Tf{3lGKU%1GtisJyEy?*?UDsJ!);@=~I<<xb^M*F_nqiOS=yyotJCR381MJjxyjL^9>MNaTgV#l6VS4C542#kA8e*IqCU?WZuM@j26o>H0pHrZ<Us^+l!&KQ3ncxcKQGS1{$cIn$^!c$*tOt4aU9$RVU0JcbX92sO$BG|K%GbB-d~0F`o|A;>FgMIRp1lYOkFQ^j&5Hbe4H-d?Rvp8o8(jBkd-upEiakT^DDdm#z@$F?6+S+eBa8vT(gLcTPwb}!Sn1PB+k@RS)_djHXD_UH8g!+L>X0E2DrbEq5uuq~_vMvw&CtCzuge-eRSnyVWKh6wncRsuAzEvy8r5Cq%d7tt=z+TEXR!=7^4jy|Qh;JF3bOot3&u&%B_`5z5>MPWu2&aWyomQ*sT=+L2e@_-WMf0XE7FM}3~icT#$(}QZ9|D#4@DylX;-hb)wslqK#<n>jN-iiF7*}pXDgDhRMcRiq8n&^B5azk3vsD?ewz+9paM`aA2pwhxP2st={J&l7phk-OXRQJH|=>>veE;&|)$>dmN3mvN)KgnDA_jJRoVlYigWjK!GURP;hT@VVzc@Fkr$Ogus$WDG&_XP~mKpEVL&!U~~#rt+>g&Q9+IpLTmQzn6RCP5~h*5kO*oc}m&H0S@Z@|f<~Mg2|p?5>FWanH^RaE52c!Q-wS$C+mMcI+KxQf@m3b+<DkjNI+?;-Kc><@=k5m#^<GUcUa-YLu;T@``9ulX5S2J3}yYJM(<j+|C%X2~xS6SHv<uFT{Eo#0pO@<#JaqMohX~?tZ3V=6*gf#8tA)DH;{wZII)HI`o;t{Pg&is?T_%QST?s^5x|65}!_#l(n%gUEPO9ufH{#EUVR&EgB7$8#H>MM!^W=(C9og%71IL@DR#H19&EClu@J91PjmIbIHzh-HS@ych8^$ciue)aHjX}L4Y&ecgyKNv%d@jWNB&sOK(pwUB`Fl4tx>PJ@_Kz!VfQf_#8yWFE9Gbab(7+#CuC24;`B)U%P@&FMRoA$^iXfTF8WUYaOMQxlbqx?60EaCqA5gfIqd#tE0Z3XC(i27B1ylqsgmdu%8!f0G@CsIUBrNuFvC}$(}Et_d_?z@#f8Z<9Wm0FJBo(R^8P}K11Q%3L@|?7muvF>nnpbu~qFZmxlJsTsUG+AF=m}`$5X_E*P-)?gOU4bn(&@%YLg^S0AzoQoRgPz0##p%(sfANb%c73^b{zZxxIN2u9omOGWv3z4iXu>iUl9J5`k{18gda%40eXWyREZgAZ49?vBj!U86?0L8JF~jT+%Xjb2|h>I5(X`L0nTOw{Q7AB{SNQKS4-qfVeE7)8uYnVasDl&yR+%IiWg5zY+ubW*l5zL_aByv>W0Y-3ENP<On?!daxY@<oU7!y~3+CMm7_<sSU<_?SwvjSGo7)>D+XiHLT~1GP*q+HJORCj9((f!%VSP&~{h$HBsUG!)ANfy#4-hL#pbjlE~Iz-M0<rWRmzf|_Q5hL#r199=mL8d_Q#wG$dNG_|s13AtSj8d_Qavoow07zQvjXlQAT(8Lg?Rs;n?gNByY$V>=fYOzirG-zmP!Ouhxrq<EygjFY|sZ~Y0*6#k?prNHzHJj2ZG!zVP8Q#@YR-hqJ&#6III-?5bR}~sdg@(F{4jp<Y4=7RoM~Qn?;tmagicT#$(}QZ9|D#4@YS2)q>Cod_M{R*3udj;qPUH{G{-sGDWa*l1(9qOMr{(U;=b}@?hE|EkiB1YOWIT6^+g}|Vnp(Ov(kB`Vb(VttIL~mr$lmqs&kY<}TD&xHm)@W}*DoxwAsen6=9LBxEiFI0;+Qd`fKnzxnH(F^_7xhM8T6CiRX{`5z92(W^M`v>k1>?MAI>I^FFstOdYmN#e>j^wzVvVj>v4{V`{8Wx*uujl@Wb0@+>bFttcY@C;D>RPxF6-nSP|vOzz^dnaX)M=JXXZ|$gmF!#4d3^)=9>S7*EE0TpNn3aX;QoMv6Roc_%|YE+b^zk26J_i1K8}hYtXQ9y3bB2Ov`p`v?#yvV@5kQ-pjtPsaTiOGJr0ps7=rMz}$j_jg?y;X++rUv=q()pePQaw*=LY<hKl+iY1?WzcKYr?HhVAH|f5vW%-L)CGLXHL$6vwZ3Z92op6r|3{-vVbmyp)u<DwX|#m!M2igkVQgbe8Nw4x8TiB4#+f{b$9XdDhoObb79l**%{pX@Hr`Ey@VI_T;16RPGtvm+37&}iaTaf392vsnEE)I{lxXAK$RS$<{scupwg}>h7B3K@#ZyiQq)4JC1QJ-2*a<;gd=@()XiS{Ti7^Q>>BnUHv3?$hr>vL9&?!+c^(tMwR}kE~Rt*yrg>3VHKoqjg^8qo)HjW2Gf#EBKdT)Pr2Ay$Ss@I&pD;Uheueb^`EFbx0cP13)<|@`>Gft7qlW4nOFO_VV%d+Q5WW)5OU@1j=dZ*u{j@c&eR{NMyi`^B)lb<4-;>k}Hj)qfAHtCvF*t)1vQR|}12X%QLy1f3@WwNXm0bFz$EH~)#LS3$|OZT(Oc;#KinE8EHf9#S?=<_K{K??(}`iyZNwfM*^Uyh$!lusuv^w>yO3Fo0v{#&Dkhgu|X(P;2Y)F`7yscBTv<~D)x_!%Y6QVee%*^A=Zeb#$haHbfp-I%nel+8Ly*{q+GP0RgN*(~Ng)ygfZlI>KWGtnX2UBg7Pry`qnls0Pp#Km!XLK0uu1ZA58Wz(!QeyYNDs*;%%*bY^OpQ&U|Px1)JX8nY0kv~b}rusF@l>{pvK>eEK=cK+}v-}X+HA_ks-}%&QmLq?_AFrDI>(gVqX1S6OBDHIlyOeglX8DnzU9+UZ;yH)PHOrAd;E#UIGG*%5ELWj~RQ;NzRurt)ENRz2tk*25az!?za?Ns-ABpFygxBqxv-O%K!8OZqT(hL(nk60AED5h!4!CAH;F{$q*DQ0;`Zdc{C^2aLn&oHE`Zde_!L@6aRJnZ6>NU$zek7i+lEH2FTd!HJB&1;Vn&p<OUbEbUdd+ecmJlkhS#tRSd+eck454`pp?Q3S=J64l#}Jw)7@8+NG>>~|9v`83f}wegp?Qp<c><w%454|9p?LzKc?_X>e1zsPhUN)|=E)J7#~7L?7@8+XXdYu|o?vL6U}zpgXdXjo9%E=8Luj5rXr4f5p7hW>?xA^ngyzW+nkN{V#~7L?7@8*#n#UNLCm5P15SqtFXdWM-d5ocXa)jpb5t_#snkPqS9v`83jG=jgp?Qp<c?_X>jG=jqp?M6Uc><w%0-<@*L-Y6u%@YjG8-8stD?LDHo?vL+a1b%dJV0okU})ZOn6hxR&^*S_JjT#G#?U;*&^(6FJi*XBfzUjL&^*S_JjT$x(ePR8f>0=~DJoXOUj;++7((-ggWn@Rsverh<$_HndugG0T<^>zQwz=GdTS<_N@$+sy_`tRQ$q8k+_Jg6eGAQF49(*sG*9ZS3yyRsEi_NcjgSzmhvqSc<}rrmabCVC336&^9+&GEDO(NAlX?NeC99!%k~cy!nNbPNle~bDQuWY0E>|!@tQMLl^%6$PRYUV6Z-$fs169`0ygI~HvKE>rM`)fLp?O^OS;qN>`WQVlkIR>n%S#W<6AaDc9PHZD^|wZoWnq@28k)y>XD2m!p+><7<k09mG|GQ#wD1thRYUVQznr2`MvYPv3_|nd49$}xG*8aZJU&D7_z2D8BQ%eX&^*S_JU&D7xZbTPLblL6IYaZfU9ZVOWc>1aXr9#WQpg&b$46)$mrFLaEBN$!Xdc&lHic;+6WVPJ&6CoPYq<pCsq`gQkF`kL)8>;Fh-WMrtLH2;_c7ce@r)xv^_*cv3RQ;SE#)Y|TiWC$B(!8{+#|Q%nD&u!w`$ETaLb##o$y>ZWOvJHTto9rv;`xUaa+cbp<edM3>dMD+cJ&}^|C$~q{_H0??bv&HEhc}VUVi?d-=CKK(L70a+V17I&`^BrK!$E8$CmH)24A%<?S3pR}0O%W38wa)>~wyan;bg+o$>5W_Ja;M(=ML^>?~aqt`c$hF}+JbbZmN_aUg!`BkIQ$via5-!$qxp}^26HNk2e-cJ8?wKzN<=0Y+{Dsgzu*OPlA$@$(=6Nuvqx##x=iZ5Ra=a3qQ7q51~G}7Ymd_rgZ@+!%NJZ6#%#0xH*TS_3_6>CLTa-sO}zi77^i04d6@z+{lw~U`3_X(wE;9|(Y#gKuEj|^OVWZ+`Rz$KW0OL_(_?islF$iT&zflDw0mmC?m7&CAQX5f+|0~cckF2M|3a%A8V%)rH%fr~K%mp}$Ch74Sc8Mp*8a4}@yV$8tBkb#RK0~cckE`|(T0vWgjGH^-Hz{NcS7atk8_{hM;n1M@<3|xF<;9|_cB}WD>J~D7IX5f+|1D6~bxCAqBF=pTr%)lj(fr~K%mtY1ifec)X8MqiTa4}@yV$8tBn1PES1D8MsE`bbO(lc=Jk%5bk3|zx+B05+kM+Pp&3|zx6Bhr&{^$c8$8MubuM|8YMjtpE38MqiSaPg6Wi;oOkj2XBDGH^-Hz{NcS7h?u4fec*3Z@E^P7W{n4z%~4eYw3=ldC9;v{C;aT@1c3pb8>Muu>c_M3Adc3hURh0z-258ruZ6~$29|&wXdOh(o=F7LkZ2}mXpaiT4)}(G)|AzSt+4;(o=G=waCys?irb^4topD<DSOJcxq^##O)F;g7wfm$=gC2nkRX=gsW^NG*9&2UB+$g0btN$4b9`8iz!BcK#?spk6Sh-=c%E2+!8oFps7=rMz}$j_jg?y;X++rUv=q()pglI^8}P>y|mCg0afh@VnJx0bd~QZV?k&hgF;=v8k)y?WAm#<jWAK8^M5qz6h@8mSB*M>nnrtQo<L46#x};(Lh}T2axu1XrV^SbJtY@I3zw~i<_YBFVr=8x)X+SRt2kY@5}GG*5oZ*g*3dj|DY=ZJh30WwXX=y^nkR8hsmoSF^SHM$rW%^ZagnJKN@$+=m3psy#c_Av>L_wt-Itv<hMmJw=ZG`dmR-EPXFFOM#upuU6kl}UL44kUhFFC}7Gfo7RT^Ry0%_n^2xM_zA&`fCg+v#$U-su{FRi^tRV9O2_3$!a5mPm+0F+041xo~d6`r^Ac*s|FV-a6PFbnt!$#m!?XBT#Y4V6Vy`A}J?R}l-8=Yd|)10w_3--BUvbw8lI8<lr;<=vo+3zfJ2QeJ#b9<i6dZvlJ$#-@ofMy3hL$=x&|mTuk^KBE&;_)Hd4_%xP?*DK2d8R3eVUssi`iz3)W<#AWuL|rf{kN#2~We?`jWe?`_Sq~ltmoixxT*_o&Z~`1DlyRg`#^FLmd|u9c7M_=V*u))uXaHQ1N`2eZpasCW0-d8sr5tH}#^J^nk$H6?0I4i4FQj^02w$QEq_WVrl<N73fJQDHDV1@gR5x-=YY^}8HjaL&@&i28OO+A!Q=WTJ&yH>@mnx$LK6^;dr;B!}auYJB=L2>1pq|~J2KDSF0)!US^I@q$J-fl|&n>8D_wfS50EQOSvtPUh_3SqlB($KO%~OMVK22Is&nC2>o)1q8>e)>u5Za~6{W2G5?e5PlsAu=Fy3%S;PcXb?cvn+d3F-m$oEmhcGpcZYRiUxepq{RxLx<kU14@+tQKE&~wV)nQ(WymedQgq?f7ED9EvP5dbm;M|qqabi*H=Y)C-R48|I(xnvUJV1pq|~JU8)>-sZt8W5}ou*l>;tSN<ngxrCq8VaH(>O_TpDoFIDb$efx6@>-h{$y;Rv7l;`?|wM&(o0P{)<>)GR9E>#Y=RLKdn6q)i;<$z0-oH$N?SLIUWfJ>D-au|>sLga=3xuFBOAw+HnkQ+keh5)&tj@%F;H-yLy0dhl#+z=u+1jr2`azlvR5Fj^%$PFFH4Iy$vh}_75+|YsC2qHIfAUA}_jUaMEh};k$H*_F3bRai`$PFQKLx|iEAUA}_4Iy$vfZPxwH-yLy0dhl#+z=u+1jr2?$PFFH4IRi0oyd(G$PFFHjU3309LNnF$c-R!Lx|iEAUAX%H*_F3gvbpcazlvR5Fj^nAUAX%H-yLy9mowG$PFQKLx|iEA~yuc4IRi09mowKazh7lBL{Lrh};MwH-g9w0dgY;aw7+FBZ%C{f!xS}+z28!g2;^^awCA;2qHIv$c+GUBY@lpAUD#H8$sko5V;XRZUm4U0pvyixe-8a1dtm6<VFCw5kPJPkQ+hdMi99nL~aO?8#$00Lga=Jxe-Ke1d$s7<VFy=5kPJPkQ+hdMgX}HKyCz)8v*1-0J#xBZUm4U0pvyixe-8a1dtm6<VFCw5kzj}KyC<;8$#qp5V;{lZU~VZLF7gdxe-8a1d$s7<VFCw5kzhTkQ)KyMi99XKyCz)8$sko0J#xFZUm7V0pvyyxe-Ke1dtm+<VFy=AwX^jksCqeh5)%CL~aC;8v*1-5V;{lZU~SYLga=JxgkJq2$35?<c0vb`P^CLtUvjweQg9U6#FZ8sjvJQ8vgNXlg2Siq3{obL<23`Yk${Ugp|L446k2F(QQge4xI(WS+6*h8qWKI!jIRxwjLfOL=RS#JVdg;r%3nT3@*}kbgZ@Cg3hAhZ2B#gqV*g4@rv5k3(X%Znd)O}XXPQ7w@AtSR}P+#ZN)x%vs^)mV!!{ilIl|~g?Pxc3wQnVVCXlP-l)&L?;mCpm+p$6Ihf*Z2#;RvPJ)s{R|4Sd8{-Ii@NcH>pg+UFB~n6bXlL+^^Y9lQA39#Gq+Ae+WaU=d=D1r)Ir&_6jC6CG;f)3=m0bad<mmPb$Pn68Ydh@GZXP!SRSrRWOanEJ+3hRL%_K_ubdh@dE9}uaC<dzIS`1XP4}`gO^GcDzK(&i7H&3t;_G#_!-rj93WvUixc2X=<Z7YopY%AqT3$>2I*xc^ZK%Iqw<qCT=2tN&Uw_Vjhhhp?;YQ~f1={#Ycoh6>rHl5?{9BySfXw^2&LW*tb_bZ1brfvH7GQq5R#;|6Z&ceVFp=I7n4I&)fG*z%LH0QWW@Y!glSs7liTm`^JvrJvKHsm)=gwJF*cNT#eY2f7Ft_81@R|z99HJcD8#r1eqw=yZ^Rl>-ED7)@-DK{j}@P<Rw1(QRtPxag;*d}bj9Jlz?6IQ_}!wO9>iWtBq7=d8q3~v<m9d+&!Bb0!+PZ|b}C`;N^pku1Cq=NO^+BZE*^c!h;=9sNKvq=58hE|Kt5KAp^J$gm!*&-W1HMV0$(~NU<0+U^yx&}6WDqzQiW(g>43cRC0^(>zkYklgN)HctobC{TzDAk*T_0;K0OiC2$Ekk7;6q)!hncf^IT0j0>ZI(+Z<<`>tR};``U^f?^@$xFtoJ;(!5KTcbovgA9Ehl(d*`YO}V~*Iu-8KJ(s6RsG!qQFwF|Em-{jPspuG`uu&vrPnYhdT{Wrd+RmZPPGquJN&p|z>KfolJ$DKJF+qCX_7VfQ>^d2+${FTvh2WKXz)CfEIkTyG4RJf;^*Xu+RT*`TP+OF7vZnwVC<(%@N?6y@<Yk6ZE3uSnN4O?T^Z#BY{Iu6HR(Q>Es|F*Io@5X>j>>5G+z9W>EYv_P;g><N|&-u3R!S4}ESnvOLTFf?CldtQ%yIVsf}6f1B$kRU#I#&WGbn%4!R`+!vI1*rx+`$i<Bx;QA-$3%komt=3gn##6JMT7D`8ngn%MazZhn+pBQV$|XNmkyaD>Rh#4l{mjD(MvSbALI8;i{8tFYP`Ox(O6Q^<xBWmk3MA2AD`PdMS3rUn!LVf(%)XXX773{l{DGy48LpdwzG-x*eo(!ta}8(q<TU5`!_1f?#0W|SssIoO4oc1c^Q>7p)Q4Y$C{R4_}*@4URtjdZDM8VXca44M0sf7;B;^-NyN#}gyNX_O(^<9sH*i_x{`00Q}$cwf^0HfAk!-G_08+@ElTbf)v+yZn3m(h9pja5m~ZInodc;}mv5aY{jk_?)r&1sye<<=aNn42n3jM_l*Y1!rkAA*Pv2Y@ugl-PI9VoE`eBAf0g@A5R_uP8Q0a9Qq299lxk0A%x~fcX-!V3kir3}!46mSA(Zu40?Fx^@=komzA#zu|u)sUa=W?D4pg3NAUsilB7cE^Z6D^%El`K6j-)R*G%etAcnG2801$zOI3m44fdg`t!<npA|nx?CZmHt*0tARZXQiZ=&rK;G?-GmyEWNse;es(h@$(-n3#VOlA{p^S$>z8kMN*XZR&6G4?V_UpAtE@R$mrtepBeY(0ZoO^)L+JzW1lma;%hZ?I=<ZFC>TK)o!u76S+UL72&NlBIjrznUm*)Xv^OF6~J8zh_4hMKydn1@s*`!GImeDe$=U|BwY^=D8bc0CTMWR)0=u>-?i^g<o&8b!0T6=<q=~Z31XzcQ>Oy-9f-cgoX9omnthvePR6`O0is}U{T+LR1}wjY=_!<uN-j5d!{duH7;q&>54W=gTuZ8)XY>fVLaO+P(pSJua@Sp=7}=%icZddrAONe?qzs<({S4MH&pbvL1AFRc1YNR)K!>0-8uhvW0?i_=h4bj51a37YnvmE$d4luN72+k3&u-#=dw&SgnB=Uq3_yUo+;a`C50`5rgZTld;~{Td~=p#4ft>eiwozOrW{wmS0HKgq~3XPNao*_J2eJK2O;Kgi9raORiGm^|sLNckYG1vltdVkyu(q*61_EEnx9qbA}rzrMfBRvXCVdgFUEvECdpDZ8KLLPhORlj*hc@xLoRI>h%=F!_Bq^i2qTKi`q!)UtRzErFSFM6xmCFdy*qeJX>0ZQkC#uH8I;Z;Rvv_8yHe@(1(A^Oo@`Z^f06T?QUC@;TeP{b}>ZJrv89x$}96Q}hn)BSCqU;9x^C&7>I9Cqt)F3R7%(jOESBp_}0~X!rUYy|>-#&HyEK_o`VvGTQ=a#*REpB2CPc<+jKYGexci(xge9<#V16JT!o(?-F;$kxbz^?6ziny+iM^R9|T)fJ&PhmH|rKsD`Fy>MWno0N^149s<cefe|R$3!*(;Gw<Cs^9k;#s(Gci|AaVn28+6Ax-3qw>5{oz2v=QlO!ubCbbC#gK0}VsC3C(#1B>di@oZgI9_oIt4_Qo+6l3OdB>A8<ecp#YFVKw~`kaS88F)rrxQBmgv2as-Yo6_w{9~&cy-=gw*xrd6Wz;A&2J)o9d4xid3HOOFZ953QRBlT5-G=4Y!f%1`TOgXK*_}wZX_i;lEbX_66_e~zWLYxFE<NU&Np`0QKZ)+fkzMudp9ImNU>>MohL3_8JU&9kw~pf$@vXynp_wzInKR5lL}<4>K+D_>{TVHr!oJ?A$Ct~t(m{EBE~(czhTZ_xSvy%~PNqYzc!m^1?}!>u?F=gx_Wk!atM)0!J4$Atp%?o);kocl?vg0T?76+j%fRtY;CKZ%o{Fvxy&5>%^7NTmI^|t3Uhh?s1Cd^mY{T`L(mKn>T075YVgaVRcvrqaMJ6D!d}crZ#e8NB_S8UR_cg0#hz4*F0SECnT`HDSRp$ec+Ep;7Xw#Tdd9Ka-n>M{0L2b^j+BBA`yuE+8s)G04r|Q!?x>29kSA9lD^Ux=M)n_ohCD+rid}cl++_7G=r}XLyjE>e9jXFmtFf>ZQaqEuJle_2?H!}$sl6*y3Xx3B$qN2A8Ec>%EbVDUV-4@ClYgI`;H!QtaNdkr>6S5qT#x%?LRaBC{+>18L19i*;bj)u_^foM+StbDkic5GHIzRYfFq%Fuuv^COg1e<#$~`|7|CCKwnM_}HSp_F(gv&o$oOSoUc3A^Y4QVV-5RAoLH3cP>)*DzJK1LRf85HNzs9ul%_!NzZ&^t|zFB;`*@gScf50V%BXxDUzush{=qlI#ib>fjryW&Db-6@Y!{497!ajwK3eTWR{^&!m1^&=&K(niPNS0BB6q~RHTthtVh0i!W;<$3k=i#rmjWx?CgOfCK5juVuMp6+4>B?q2pxr35@(aIG_Algf-4LHFH96aI7-KuCk=63{aM^e@NcS{M=5wVTum1;Jm^&HCdF@xfksHGS3mJVs9g`7KP5X?Ga+^S%EkWvmE#v<4FsrQ$Cd^`o8k6?LTHE*|#je}G+cKJA43N+DJCduqn+ZH)2OJkO&*8<WP(KsV<ijIUbZHm76X3AqTWhrt_y;0+W*_WdKto=d56hQ;$2tMbCAdpW0PO&d#;vDfL!FaNX@r>$qOqVSqRb93SS+aiIgP7J${ZPs}WED4n;YJ1q2J%}!dIbCLif8h|FMf4sBUS(Q1miJNdzP{}L6@n|4CJL{ZoS|CQ=^ssy*~vFwdNxtjsDTfLrX0g%|&CEo3>Ld9R9Ayl$)uj>~iz(-y=QsoN_Z2on1af_(X3^D~cA8R*mLSuj)~VR}7w>R?c<)<LW-l=%*O`jU0>|H*j3N{_Fh5)Uy5WdB+G=H|Na*OdEhut`}^1Va9*`2fP!3dE;&NIIo(OZ=>sXjW^%;`cu5C4?(zQ<=ZIqte3k#XLceH7W*oJ%ZRPQ^Ljtd@>)0Zt}%#PwzmhQUmtvY6$E{JeznYeyUD6~`8MS$U)m~6DO=rut-=zrJtg4J1gY`p*9WM#Ls0|6Yo<(-qQ;|NAE??02JK6&j~)yu(;X>TKaZrSK9_(6+CRZu0SZ}B;Yj0NNfdbYGG4!nmE1wOjItsBQesTr0=<0d9n-2u6-uFEoZF?8w_+$;o;B*pgOX@t6h*=pC0qj~+)T4bxHuxyy{lPb)s-SnF|bCiimWN=uBXpRdQiZ5451uDxY7m4A*_|q*7)I82~7vkKkkoXpI34nu9+NrCLj0GY8c<FDID}ZiyS+v(rQ@5e9hvZY>1hZHqJDAT++2WqlyCFt(6OT*BMgzTAFr(R?hb}to}2yqnNLX{nj%>eX|-4bnQ2*0NY*LWKRIF$!LLKt&K4Wr5P&^ryWyk;T&&W!*;sml{E~#Ou_!(uW~Re8qDA|Gu=ugYG%5X)Ea(^{V}?V2GNr^#p)r*JOmUu1k?|{p0<k)N|8|RpqPZ)wyK2kwrW2<)1-tk)3Cb%mmBicM7*)8ly>%13H91vl~97>60ScbEaetez)}iwQLgOkG-NpqSq?*9ry*;wdNX7#d@);zdj>;Rwra@A)r#CR8nT>*%!eVb(~#vfWH}6Z9fqvx7_CGXcSH6!OGB2!kQohm9fmB2AqyJvLPHibWC26o3v^4ZH6XRtfYe&!NUcSXT5CXRt%0ev2By{;J+&4cskH{C)*?);MVMM^Kx!?5)LMk8wFactB1o-8M`|s?)LH{mYmFnd7GY|wfvL5|ky?u|wbsDYS_4yS4M?puAhp)O)LI0owFact8jxCR^we6^Q)|(YT5BAswFaivB229{Ftyfz)LMk8wFaiv8jxCxj?`Loq}C!#tu>C+T6Cn=B229{j?`Loq}C!#tu-*U*1*(S15#@ZOsz$jT8kjH)_~Mn15#^^o?45J)LP?6t;LvHi!im;I8tjdq}C!#tu>C+S`4YR=t!+KAhp(j)LH{mYZ0W@8jxCRU}~*_skH{A)*?);MUYyHA+^@P)LPV2YcZtO8kky(dTK3()LJotN8O77buR|gy%<N`i*eMw7*O|uu<ix*x)-C@y%<N`i-C172<u+ZQTJkC-3!9H7j)FU7+Cj$u<ivNbuS3(UJR^zF|h6hLEVc1buR|iy&$N2F`(|nz`7R$>Rt?}doi%?#eljO1a&V6>RwQ<dog<5i*eMw7)RZUfpstFsCzMvx)%fMUeHnZVjOiZ2G+fxqwWPAbuS3(UJR^zL0I>Kpzg)Mx)+3XF9_;h46J)Gu<pfxx)%fMUJR^zF`(`RLEQ_2x);>zUW}ve#W?C-FxI`GqwdAPx)+RfFX*UyF|h6hW8Din>Rt?}doiHy#W?C-jHB+wz`7R%buXyby%@dj#lX531a&VM>Rt?}dqGh5f_vSI0d+43>RxcKdog<5i=FPQ<Vv&#1D-Q?qA^6qHfzBB8_dj!*1pdTPye7Ylb*GX+<W%-t3PKRJ#C+v_w4VHcu$`*i=MX6ynFt4Y0o8to)HKLCF`EG$n1GTE4P=NdrB!O_q^N4o##9+67D`5Wa>P7bLoo8TzlR{?Ara+L31V5o)IE#o^eE?J^y=Onp0V(y!)H-2$W^7aD7uAfwKG!))(d3@29S;gVg3!2}{aE`^nUm>~sW0ol^-VU!w7Zu9T%{a~dI&C4#a{u=!1Sgu3!q=da2mP?jr?z9`SzN4`Trf^$qDWVS<NNrJP$44c^wox`8~@2fv&rbCx12;O3$RFUV<)R6?UrOb`!EPmkZ98WmL%5b+?v*b85h9nqA$%|+|DJYeoRGAe~TSSIKfoErkl!*K9Ed%1v+M}5PacFJP$bc9ekBd2521N4qe(h%V42VPPpJoQcq18<z1LE+~(N{`TGawEt^yo?Sh8HHjQlOdvk*rdrC(+vyUC_Q{KqM<QS=+Y^h@{q?*$fBPt{7Om!l!fOc{@+bfM^qbW<d1mJTf4X7O;#Ydc%rSMiRYYr6)a!-p~@5O?NE=B3bdus=b;4k*q`}b%xQ^{ebdrRNmE<cY`u6RNneadGR&X42YvB&p)P?0dZ7Kh`XmP10rGVicu6klci)pB&=OAit>tJB?Ds7MG<VG^0+H+qAnPfM}H}gvWJoZaTMjbNG${6usWEL0dZKBOV5B<IZ~*a0g(!a3)M0p4y(r*xdw;T+Vl*FBZ^cvsY(V!g4z{?wJWG_r1g~yhy!a^44dvjs?2~mqTaSg$YAXXg4z{?wJQeJt{70eVqooxfwe0J)UNo$H79V*30!kR*POsLCveRPTyyHKId#{Zz%?gu%?Vs{0@s|tH79V*30!jm*POsLCv?pTU2{U$oX|Dr!!>7g%?Vv|M%SFtH79V*30!jm*PPHbCv?pTU2_80oWM0FaLox^a{||#z%?gu%?Vs{0@s|tH79V*30!kR*PPHbCv?r}aLpNAb4J&k&^2dt%^6*D0@s|tH79V*30-qS*PPHbCveRPTyp}~oX|BVbj=A}b3)gg&^0G?%?Vs{0@s|tH79h<30-qS*PPHbXLQXOU2_80oWV6`aLox_b4J&k(KTmu%^6*DM%SFdHD_?m8C-Kl*PPKcXK>9KTyqB3oV#nz=$bRS<_xYmgKN&<nlrfO46ZqYYtG=BGq~mqt~rBi&ghymy5@wgIiYLLhigvgniIO_jIKGOYtG=BGrHyst~rBi&ghymxaJJ5IiqXN;F>eI<_xYmgKN&<nlrfO46ZqYYtG=BGq~oAt~npBIiYJ#=$bRS=7g>}p=-|QnlrlQ46Zq&YtG=BGq~oAt~rBi&fuCey5<b7IiqXN=$bRQ=8Ud6qifFKnlrlQjIKF@YtHDJGrHykt~sG=&ghyGxaNeeIiqXN;F>eK=7g>}foo3aniIO_1g<%uYfk8z6S(Ho(|GKAEj5kDC&z6~<H4B5gE5T<LmCg!pNt5d-9@WC-_m%n#yXcY9(<(n*llVWk4<Q4JorfC!I;LwekFrr8Pj+$r1AI+Mo;6xM;edM>$Wr=o6ypD@R7!YF^z})N?u21Oyj|j#)C19hhQ2HcFEoxw3fz0FpY;m8V`1<BDSih@sOUzLp+TK$F}9N92+HT-Tn65f-Q~5#55i=I6RJZwKN_KX*@XE+t-y@J2J;cP2({kjR%)B9x3zFLSk1-<6&L)gmZ5VP+c{R$F{H*+`lPzKYE1Vem;Wx_qW-C`vrsh1%vyg@Vwqn4esY7xPQymg8O&JHMpOT;QrmD1@~{t)vl31aK99u*9(r;;C{y7eiI~5kvE|P_cI3fn-qD9ya^?^e?LnNCR{DJU$Xt{HBddc-#_{*gZuq(`^w;cPXm{6`gvX(f%<u18<F~P%hc`!WEoMr5|Cv?{YHS7$nenqBA|!%7XdA_Kjrf%eV6abFnyQr$~b+S{I9qYkOHm&0{Vr35b)}0=C2IxuOs+?fEJ~nWjQQLKg)7hl>YQGuXY)rjGf@v*;N1+tw#fERDFvE9!E4VL%@EdOl;A>1Tn+I`s)#77}l>`t7bJi!unOn77a{CG_VSJ_dv3R(ZB;*Io}H<AbK?Lz_5Nk!us`xYcw!nG_dzn0|OUC1CQRum})ez@^B6HTP+%x<64Ww>n!_{MhVlNE%M(e8L&U>ep|%!Tk(Jl`!~W;=kJN<3D4Z0OPsz5R)YCmuz64(5G+Ia{dX@QlqmhNud|g%{tw}<!TwH&2z{5WhmFq`>hF|=vPBTT%Qk_K5&A<X+=$`#Y7%dM?l!x?X3s|Uv)yF%B5IoKu%gbhRZ}IfSmnC1M1(T6a;k&|yTD*it9A*Sy)LlVvyoHYc889txw=3v5>`tP*R1t0=<KJah-=1rG%-T8)zxej8|ZV}ybRpD><SE0-AmZK3{NTOo0m#Z{Ht$X25ep^a}qje*EcUi6AZS@O0anu$L3`-wav@UB0rkT0Gk(U!6l~>x6R9EF#6_YXdb_oPzg3KbZlNWQ`@|3%GHu7!REzU)Kp5`HZS{`+dVJto0kEbmw}rXa=G%37q`vJfXxfJP;tSF>*i%=qOO}4#?8x4_}7-TX`7d)Z45H^`V0=X&C6_?mjRoX5$)~kntk)ab@TG%ZYTq|aPwkm5l0k_n3a%SmK8LgIbXpyFWbVd9yd8*^D=PrGLFs5{x;j@g>dsixOt(%<JQ?WFXPy}Y}wu(o;&;IWgMHA-DLI1$=NqAgqs&CJg=WP*Uiho&5H?ALttmyybMjDSwmoF-@I%>*}Uv$saG0j+q_V=fBg`=Y)gjaAI`mtesFbzW0c&K=m%3bE<-PNmEDa~d|NUssj%-`EG#KDHujtw5|gZKT3oUhDNEo-COq>Woy-(!4G`*u=Ldu;8x<GoLP~5y)P8cGVy8Z_k@08Wg!o9oO9{MGcX;&1V0CyDH>?iNfV+rZxu!WhbT~ZYxUk6m!lE-3hi9Dk6;;CO@DO-KF5%sa$WL&1u#r>VRv4bU!!z)*;y5lVYEQ-Cq3#o9Kee{Z><$k!F+z2Cl!c2oF`L6P%4K3(Ps-lJk}9v<n<T|H8p9Q08;yKsc(%Qazp8Cz;_tST$>$YUgH0;mm=vkzAr*Pz4P94alVRzg%Pyl(o-UegW>S<3o^@MNB)iLPjG3tfE|hFoM<G~LgYYdzJ}(eT?8$|g{kdD{JS<czOH~V{(?aL5B^if>(y=9(xFs2Ap>%FZ=3${|#xCKFxl_7@(qW-=Sm?wp3E`H6jxEVV3k4(2e$qlGS}37~5?bg43nj2nLJw_Uvgq(K1H4QKFAKuU0`Rf`yet4OONW;a5dKCGUI2s_1mPJ$cmWVz0E8z1;iZG{f9%TT*p;tiS1#wSd>p%SI(Fsb*p(05l@spD$GIz)V^_Y8UAdgQayfS8a_q|G*p(05l@HvNk7HLZxGP_{E0<$eF1RZf+?5ON$^~}i0=sfS0Bsxq8Xo`}BY-v#KqCau2mmw!0F3}ZqXR%22Y|*0fW`=*4Fu2#0W>-QG(iCELICYT0Bsxq8Xo`}BY-v#KqCau2mv$!0Br$)ws6aN<Cark%SpK9WZZHxY&jXWoD5q|?pw}dV}9etoMB_mxG@*pm@{n588+qw8*}a(b3WH}KGyVktm%BN>El?_=~&apv8E4P(+St~ajxlntm*Su)A?M}`B>BWSkw7f(+95U1K0F%tm%wv`ouMzk2RffO=n!w8P{}%HJxEiXY{(q;dRU5bqjdi1YS3R*G=Gc5AeDPyly(Y?s0hCa(LZ>UN;|J_jP#P7kJ$Rylw)oo6zeXhu1BK*Dc_6GkDz-yzU8J_W-Y(!0V<yk4>D%xXfcQ%{(oG74><nx^6M^wVYDa<}uFaXkO>BiSwBKKuL#1eI8?+$2d4R92@0GuXr<*pw#>AF{g+g(19Mz13jP<Js1aizz2FT4)kCkdccStj1xVe13j1rdO#<7KnHq22YNsUdN2?@7>FK>13e%_4<@1qbf5=>=m8;mK!_d?pa%r#K{`wl_|}AHhG(1i*w3!Qk&APmaO8rr9NThG&HT8)uipObGgA2PJ|m?Y>oZcJ_~aL&g)5h$&4coE(cF^@(XRe%Q&K>2HYG`*GcP>byq7}V?UcRDdxf$<D0AULsM(%j9=mWJTQHAJoW};vV*}=~0rS{^d2IA~Y~Vb0;XF2A9ve81Eu6;&%wq%Qu?h3o==0d;t6Ob~`rxitn|&nPjDTjZHfww+081}~rB@F=(_Xv*M}zT2E;;17P%b&-5|E2QE=IW+<QgCsgIt<(^J-ovjMua#)mvOmE`sqQ9IpxErC!kbgCXUTL#~B#$sw13Tm*6v%0(d80J#X{((H>@gB`fbwX8{n3uco`V7vs!Yr%L4jF%kaC87D0Yoc6y$i*NRfn0=g5y&+_F8U8L8e_%'

def main():
    cands = candidates()
    log('candidates:', len(cands))
    cert = zlib.decompress(base64.b85decode(CERT)).decode().split(';')
    assert len(cert) == len(cands), 'certificate length'
    reps = {}
    for pieces, entry in zip(cands, cert):
        cid, *el = map(int, entry.split(','))
        s = relabel(slack(pieces), el)
        if cid not in reps: reps[cid] = s
        elif reps[cid] != s: raise SystemExit('candidate not equivalent to its claimed class')
    assert sorted(reps) == list(range(len(reps)))
    log('every candidate equals one of', len(reps), 'representatives after a relabelling')
    pos = [int((i >> 7) == 0 and ((i >> 2) & 1) == 0) for i in range(512)]   # p(a=0,b=0|x=0,y=0) >= 0
    allr = [pos] + [reps[c] for c in range(len(reps))]
    for s in allr:
        assert min(s) >= 0 and max(s) > 0
        tight = [i for i in range(512) if s[i] == 0]
        assert rank_np_mod(CGV[tight]) == 39, 'not a facet'
    log('all', len(allr), 'representatives are facets (tight vertices of rank 39)')
    invs = [invariant(s) for s in allr]
    assert len(set(map(tuple, invs))) == len(allr), 'two representatives not separated'
    log('representatives pairwise inequivalent')
    N = len(allr)
    print('{"interval": ["%d", "%d"]}' % (N, N))

if __name__ == '__main__':
    main()
