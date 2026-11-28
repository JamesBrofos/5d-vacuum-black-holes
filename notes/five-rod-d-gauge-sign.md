# A winding constraint from the lower D gauge

**Exact computation.** On the singly spinning slice \(j_2=0\), write \(x=f_1^D,t=f_1^E,d=\lambda_D,e=\lambda_E,h=\lambda_H\). The endpoint contraction from the common-endpoint transfer and the lower spatial gauge \(G_D\) of D obey the off-shell polynomial identity
\[
 2h [dt+(d+t)x]r_D^-=h(d+t)G_D-dn(d+e).
\]
The symbolic verification uses the eight physical residues in the convention of (19) in the 2021 paper and the unmodified finite endpoint transfers (143)–(147) of the 2020 paper. It leaves both angular velocities and all four finite jumps free. Thus positive lengths, the equation \(G_D=0\) and \(r_D^->0\) give the strict sign opposite to \(n\) for \(dt+(d+t)x\) when \(n\ne0\). At \(n=0\) it vanishes. No corner balance equation enters this test. The same script verifies the independent left sign numerator \(2(h+d)(h+d+e)r_L^+=-h(h+d)+n(h+d)(x+t)-ht+ntx\). [Original matrices](five-rod-system.md) · [Symbolic identity and controls](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_d_gauge_sign.py)

At the signed static control \(n=2,h=d=e=1,x=-1/2,t=0\), the bracket is \(-1/2\) and \(r_D^-=4\). At \(n=0,h=1,d=1/6,e=1/2,x=-1/12,t=1/6\) the bracket vanishes and \(r_D^-=3/2\). Both controls meet every skew equation, finite gauge and endpoint sign. At the reference balanced ring with E deleted the second corner and its separate residue disappear. [Nonpositive-winding elimination](five-rod-nonpositive-winding.md)
