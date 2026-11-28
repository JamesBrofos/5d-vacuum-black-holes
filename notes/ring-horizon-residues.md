# What the remote axis corners contribute on a ring horizon

Take the signed symmetric single-horizon system with an arbitrary admissible finite axis list on either side, in the convention of the [angular horizon theorem](general-horizon-form.md). For index zero the two primitive horizon neighbors are equal up to sign. Choose either generator \(v\), let \(n=(-v_2,v_1)^T\), and put \(t=(y-A)/h\), \(h=B-A>0\). Write \(G=-P\widetilde F_H P^T\), where \(P=[I,-tj]\). The endpoint matrices are \(c_A nn^T,c_B nn^T\), with \(c_A=1/(D_+H_-)\) and \(c_B=1/(R_-H_+)\). Their interpolation has rank one for the entire interval. Information about the other angular direction comes from the ordinary corners.

For every node \(x\) strictly outside \([A,B]\), let \(R_x\) be the residue of \(-G\) at \(x\), multiplied by \(+1\) on the left and \(-1\) on the right. The native matrix theorem gives \(R_x\succeq0\) and rank at most one. Define
\[
 K(y)=\sum_x \frac{h^2 R_x}{|A-x|\,|B-x|\,|y-x|},\qquad
 c(y)=(1-t)c_A+t c_B .
\]
The affine part of \(G\) equals its own endpoint interpolant. Subtract that interpolant from each simple pole, clearing the three linear denominators, to find
\[
 G(y)=c(y)nn^T+t(1-t)K(y).
\]
Taking a two-by-two determinant and using \(\operatorname{adj}(nn^T)=vv^T\) gives the bound
\[
 c(y)\,v^TK(y)v + t(1-t)\det K(y)
     = \frac{\det G(y)}{t(1-t)} \le 1 \quad (A<y<B).
\]
The inequality is the native inverse-matrix determinant bound. Both terms on the left are nonnegative. In particular a ring solution must obey a bound on the *sum over every ordinary corner* in its collapsing angular direction. The second term is strictly positive exactly when at least two residue ranges span the angular plane. Extra nodes alone do not imply this spanning condition. [Horizon residue signs, endpoint values and determinant bound](general-horizon-form.md)

There is also a scalar test for how many nodes couple to \(v\). Put \(W=v^TKv=\sum_x w_x/|y-x|\), where \(w_x=h^2v^TR_xv/(|A-x||B-x|)\). Writing \(b_x=w_x/|y-x|\) and \(u_x=-1/(y-x)\) gives \(W'=\sum b_xu_x\) and \(W''=2\sum b_xu_x^2\). Thus
\[
 WW''/2-(W')^2=\sum_{x<z} b_x b_z(u_x-u_z)^2 .
\]
For \(W>0\), its reciprocal is affine for one coupled node and strictly concave for two or more. The identity also applies when all projected weights vanish. On a regular open horizon the angular Gram block is positive definite. Its value in the direction \(v\) is at most \(v^TGv\) by the Schur complement and the negative native horizon entry, so at least one node couples.

The ordinary balanced four-rod ring has one finite axis. Its unique remote node supplies the missing direction and the pair terms vanish. On the signed static six-rod controls with two finite axes on the left and one on the right, or three on the right, exactly two nodes couple. At the midpoint their respective determinants \(\det K\) are \(17836/71875\) and \(4116/204125\), and both curvature sums are positive. These diagrams are unbalanced. The inequalities give a way to test a proposed balance mechanism against exact data. The formulas are necessary conditions before imposing balance. They leave the arbitrary rotating ring with additional cycles open. The [exact checker](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_horizon_residues.py) constructs the matrices of the balanced ring and signed multi-axis controls and tests the identities at symbolic horizon coordinate.

## A spin bound for a chain on one side

A further exclusion uses two ordinary corner balances. Place all finite axes on the right, with at least two, and assume every corner balances. The [terminal determinant](bubble-five-rod.md) rules out a terminal vector \((m,1)\) with \(m\ne0\). Smoothness against the right exterior allows this normalization, so only \((0,1)\) remains. Set \(\gamma=j_2 f_0^L\). The first-pole time skew and the empty-left exterior minor give \(\gamma\ge0\) and \(j_2^2\le\gamma(h+\gamma)\) at arbitrary chain length. The [two terminal balances](six-rod-terminal-zero.md) give \(\sqrt h+\sqrt{h+\gamma}<1/2\), hence \(h<1/16\). Squaring gives \(\gamma<1/4-\sqrt h\) and \(h+\gamma<(1/2-\sqrt h)^2\). Therefore
\[
 |j_2|<(1/2-\sqrt h)\sqrt{1/4-\sqrt h}<1/4 .
\]
The spin is the component in the left exterior generator's direction in the fixed asymptotic basis. Reflection interchanges the two spin labels for left-sided chains. This excludes a range of angular momenta uniformly in the number of axes. The four-rod ring lacks the second ordinary corner needed for the terminal estimate. For chains with finite axes on both sides the empty-left time minor used here does not apply.

## A horizon-length exclusion for every number and placement of extra axes

If an index-zero diagram with at least two finite axes balances at every ordinary corner, then in the doubled mass units of the transfer system
\[
                    0<h=\lambda_H<1-\sqrt3/2 \simeq 0.133975 .
\]
If both sides have finite axes, apply the [two exterior corner theorem](split-ring-outer-corners.md). At the corner with the larger balanced residue the proof gives \(h<(u-2)/(u^2-1)\), with \(u=\sqrt{1+1/d}>1\) and \(d\) the total length on that side. Completing the square bounds the right hand side by \(1-\sqrt3/2\). If only one side has finite axes, the preceding two-corner argument gives \(h<1/16<1-\sqrt3/2\). Reflection covers either ordering. The known four-rod ring at \(h=3/7\) has one finite axis and lies above this threshold. The bound excludes an entire range of positive horizon lengths with any two spins. Small positive \(h\) remains accessible to the necessary inequalities on some longer diagrams.
