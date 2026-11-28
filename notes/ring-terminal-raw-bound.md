# A uniform raw defect on short terminal chains

Consider signed native two-spin data on \(L,H,A_1,\dots,A_k,R\), with \(k\ge2\), positive lengths, smooth primitive axis junctions and \(A_k=L\) up to sign. Let \(h\) be the horizon length, \(s\) the sum of the first \(k-1\) finite lengths and \(S\) the sum of all \(k\). At the last two ordinary corners, let \((p,r)\), \((q,u)\) be the outgoing and incoming positive doubled LT magnitudes. Define the undoubled raw gaps \(b=(p-r)/2\), \(c=(q-u)/2\). All statements below are independent of the count or directions of earlier rods.

Write \(\gamma=j_2 f^L_0\ge0\), \(X=\sqrt{P(s)}\), \(Y=\sqrt{P(S)}\), \(\mu=(h+s)/(h+S)\), where \(P(v)=1+1/v+\gamma/[v(h+v)]\). The smooth-corner products give \(pr=X^2\), \(qu=Y^2\). The native time minor gives the strict inequality \(q>1+\mu r\) before any balance is imposed. [General corner products](general-corner-products.md) · [Native terminal time minor](ring-one-sided-horizon-bridge.md)

**Raw bound.** Whenever \(\Delta=1+\mu X-Y\ge0\), one has
\[
          \max(b,c)>\frac{\Delta}{2(1+\mu)}.
\]
Indeed \(q-Y=2q c/(q+Y)\) and \(X-r=2r b/(r+X)\). Adding them with weight \(\mu\) gives
\[
     2\frac q{q+Y}c+2\mu\frac r{r+X}b
            =\Delta+(q-1-\mu r)>\Delta .
\]
At least one gap is positive. The two weights before multiplication by \(2,2\mu\) are strictly between zero and one, giving the stated bound also when one of the two gaps is negative.

**Uniform regime and product ordering.** If
\[
                   sS(1+2h+s+S)\le h(h+\gamma),
\]
then \(\max(b,c)>1/4\) and \(p q>r u\). To see this, set \(W(v)^2=(h+v)^2P(v)\). Direct subtraction gives
\[
 \frac{W(S)^2-W(s)^2}{S-s}=1+2h+s+S-\frac{h(h+\gamma)}{sS}.
\]
The hypothesis implies \(Y\le\mu X\). Thus \(\Delta\ge1\) and \(0<\mu<1\). The product ratio is exactly \((qX/(rY))^2\), where \(q/r>\mu+1/r>\mu\). Conversely, if a signed native point reverses or saturates the product ordering, it must have \(Y/X>\mu\) and \(r>1/(Y/X-\mu)\). A uniform inequality for all lengths remains open.

For example, if \(h\to0\) and \(s/h,S/h\to 1/3\), the stated regime holds eventually, since \(\gamma\ge0\). Relative mismatches can shrink on this approach, but at least one raw gap is larger than \(1/4\). An interval-certified six-rod two-spin point at \(h\simeq3.23468024\times10^{-5}\) has \((b,c)=(1.88036959,1.93409034)\), lower bound 0.43978351 and product ratio 1.02527663. At the ordinary balanced four-rod ring (one finite axis) there are no two distinct terminal corners or positive \(s\), so the argument does not apply. [Six-rod point](ring-implicit-balance-search.md) · [Balanced ring controls](one-axis-ring.md)

Run `uv run python scripts/ring_terminal_raw_bound.py` for exact symbolic identities, and `uv run python scripts/ring_gauge_interval.py --source data/ring-implicit-edge-search.json --diagram '0-0-one3-free horizon-free horizon' --key closest --raw-bound` for the signed control and its open-rod signatures. [Exact checks](https://github.com/JamesBrofos/5d-vacuum-black-holes/blob/research-record/scripts/ring_terminal_raw_bound.py)
