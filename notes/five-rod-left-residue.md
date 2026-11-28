# A sum formula for the left residue on the single-spin slice

**Exact computation.** For every winding on \(j_2=0\), let \(d=\lambda_D,e=\lambda_E,s=d+e,t=f_1^E\) and impose the lower E spatial gauge. The original endpoint residues satisfy
\[
 1+2r_L^+=\frac{d}{1+d}\left(\frac{t}{e}\right)^2 2r_E^-
              +\frac{s}{1+s}2r_R^- .
\]
Off the gauge surface, the left side minus the right side equals \(-dtG_E/[(1+d)e^2]\) in the doubled-coordinate convention of (19). The script verifies the equality directly in the unmodified five-rod endpoint matrices of the 2020 paper (143)–(147), without either corner condition, a division by spin, or a symmetry assumption. With \(r_L^+<0,r_E^-,r_R^->0\), it follows that \(-1/2<r_L^+<0\) and \(2r_R^-<1+1/s\). Combining the latter with the outer product gives \(b_{ER}>-1/(1+2s)\) on symmetric data. On joint balance this formula reduces to \(1+2r_L^+=a(t/e)^2+b\) with \(a=\sqrt{d/(1+d)}, b=\sqrt{s/(1+s)}\). [Matrix check](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/five_rod_left_residue.py) · [Positive-winding constraints](five-rod-positive-jumps.md)

At the signed static winding-zero control \(d=1/6,e=1/2,x=-1/12,t=1/6\) the left residue is \(-12/35\) and the squared-jump term is \(1/21\). At the signed winding-two static control \(d=e=1,x=-1/2,t=0\) the left residue is \(-1/3\). The two-corner formula requires positive \(e\) and the reference balanced ring at \(n=0\) has E deleted.
