# Exact width-two verification over rational polyhedra

Consider an explicitly listed rational ReLU network with at most two units in every hidden layer, an affine output, and an input in a rational polyhedron specified by affine inequalities. Input and output dimensions may vary. Deciding whether the output intersects a rational polyhedron is in polynomial time. In particular, rational boxes with any number of input features admit exact threshold checking. For iterations of a fixed width-two map, an explicitly given unary time bound can be handled by composing copies of the map.

## Bounded domains

Append a zero unit to each width-one layer. Compose each prefix of the affine layer maps without applying ReLU. A prefix that uses the all-active mask has an input preimage given by two additional affine inequalities per layer. Until a coordinate is assigned the inactive mask, the forward map on this preimage is the affine prefix just computed.

Partition by the first layer \(j\) assigned any of the three masks other than all-active, with a separate always-active case. There are at most \(3L+1\) cases for \(L\) hidden layers. Each case applies closed sign inequalities. A zero preactivation can belong to more than one case since both affine expressions agree there. For the first-inactive cases the domain in original input coordinates is a compact convex polytope. The state just after layer \(j\) is either the origin or a full interval on one coordinate axis. Optimize the remaining active affine coordinate in both directions with rational linear programming. The extrema are attained. Convexity shows that the intermediate coordinates are attained as well.

The suffix can therefore be verified by the [published rational interval solver](https://doi.org/10.5281/zenodo.24745254), using the axis interval as its input. To intersect a rational polyhedral output target, intersect the target inequalities with each segment in the exact reachable set after the affine output map. Each such problem has one parameter. In the always-active case the entire network is affine, so one feasibility LP in the original input variables suffices. The same procedure gives the exact scalar output range on a nonempty bounded domain.

The affine prefix coefficients and all newly introduced sign inequalities have polynomial bit length. A common denominator at each layer can be chosen as the product of its parameter denominators. After affine composition the denominator divides the product of the layer denominators. Numerator growth is bounded by the product of layer norms, or by augmenting the affine maps with a constant coordinate and bounding entries of the matrix products. The LPs use the explicitly written input inequalities plus at most \(2L\) signs and rational affine objectives. Their point witnesses and finite optima have polynomial bit length, including for lower-dimensional polytopes. Each suffix invocation therefore has a polynomial-size input. Empty cases can be discarded by feasibility checks.

## Unbounded domains

For the existential decision problem, a uniform bound reduces unbounded domains to the bounded case. For any fixed full activation pattern, the feasibility conditions on the input are linear. They consist of the input inequalities, two signs per layer, and the output-target inequalities after the affine map for that pattern. Bounds on the coefficients of affine products hold uniformly over activation masks, which only zero some rows. Clear the denominators of every row. Choose \(m,H\) bounding the number of rows and the largest absolute integer coefficient, including the right-hand sides, over every pattern. We can take \(H\ge1\), with \(\log H\) polynomial in the total description length. For \(m=0\) there is nothing to bound.

Writing each unrestricted input coordinate as a difference of two nonnegative variables and adding nonnegative slacks gives a system \(Az=b\) with \(z\ge0\). If feasible, choose a solution with minimum support. Its active columns are linearly independent, since a dependence lets a nonzero coefficient reach zero along one of the two signs without making any other coefficient negative. Choose a nonsingular square row minor of those columns. Cramer's rule bounds each active value by \(m!H^m\), since the denominator is a nonzero integer and there are at most \(m\) selected columns. The resulting input has magnitude at most \(2m!H^m\) in each coordinate. Intersect the original polyhedron with this box, whose endpoints have polynomial bit length. Every feasible activation pattern still has a feasible point in the clipped domain.

## Exact replay

The planar script reuses the published interval solver after the first exit. It agrees on exact scalar extrema with exhaustive input-space polygon refinement in 240 cases with depths up to six, including segments, singletons, and empty inputs. For the triangle \(x,y\ge0,\ x+y\le1\), the affine output \(x+y-3/2\) has range \([-3/2,-1/2]\). Replacing the coupled triangle by its coordinate box changes the upper endpoint to \(1/2\) and invents a zero. The general high-dimensional algorithm uses polynomial-time rational LP.

```sh
python3 -B research/four-problem-screening-2026-12-02/width_two_polytope.py
```
