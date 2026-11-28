# Exact adjacent double-soft controls

The hard legs are ordered as `l, M1, M2, r`. The soft legs have momenta `x p, x q`, with the latter amputated. The metric is the polarization of the determinant of a two-by-two matrix. Each script checks nullness, conservation, the two endpoint units, and both derivatives of the amputated hard numerator at each of its four roots.

Run from this directory.

~~~sh
python -I -B soft_controls.py
wolframscript -file soft_controls.wls
~~~

The Python script writes out the four- and six-point Cayley tree topologies. The Wolfram script builds their ordered odd partitions from the recursion. Both use exact rational functions of `x` and the same conventions for signs, roots and the metric. They print results and return a nonzero exit status if a comparison fails.

| Input | Coefficients at orders 0, 1, 2 | What it tests |
| --- | --- | --- |
| W | 93/7, −7, −18 | G1, G2 at each root, the exceptional weights and all nine prescribed changes of sign, numerator, root or derivative |
| Ws, splitting 1/2 | 0, 0, 3/2 | Equal split |
| Ws, splitting 2/5 | 0, 0, 36/25 | Unequal split |
| Ws, splitting 0 or 1 | 0, 0, 0 | Single-soft endpoints |
| Additional null pair | −1/2, 3/2, −5 | The first hard leg pairs to zero with p. Both neighboring hard legs recoil, and both physical endpoint denominators are units. |

For the last row take `p=(1,1,1,1)` and `q=(3,1,6,2)`. The two recoil velocities are `(-4,-2,0,0)` and `(0,0,-7,-3)`. The pairings of the right and left hard legs with `p+q` are −2 and 3 in the paper's neighbor convention.
