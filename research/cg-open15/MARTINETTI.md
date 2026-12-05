# A geometric obstruction to adjacent-pair reduction

A Martinetti reduction of a cubic Levi graph can delete an adjacent
point and line and pair their four remaining neighbours. Its
geometric effect cannot be decided from the realizability of the
reconnected graph alone. Martinetti reducibility and the fact that
the Anti-Pappian configuration is a one-point extension of a
geometric nine-point configuration appear in the literature. The
calculation below isolates the exact failed equation and supplies
small integer coordinates for the reduced graph.
[Boben, The Reduction of `n₃` Configurations](https://arxiv.org/abs/math/0505136) ·
[Kocay, Coordinatizing `n₃` configurations, §5](https://doi.org/10.26493/1855-3974.1059.4be) ·
[Glynn, On the Anti-Pappian `10₃` and its Construction](https://doi.org/10.1023/A:1005167220050)

Mark the two old points `p₁,p₂` and the two old lines `L₁,L₂`.
The actual reconstruction adds `x=L₁∩L₂` and `m=p₁p₂` and requires
`x∈m`. This last incidence has the equation

```text
L₁(p₁) L₂(p₂) − L₁(p₂) L₂(p₁) = 0.
```

The reduced graph reinstates two incidences among the old labels.
At exact exterior coordinates where all four displayed evaluations
should be nonzero, its condition involves the ratio of the two
products being one. The two reconnections instead try to set one
product to zero.

## Exact negative and positive pair

The Anti-Pappian has a quadrangle `p₁,…,p₄` and a dual
quadrangle `L₁,…,L₄`. For each pair `i<j`, let `mᵢⱼ=pᵢpⱼ`
and `xᵢⱼ=Lᵢ∩Lⱼ`, and require `xᵢⱼ∈mᵢⱼ`. All sixteen
`Lᵢ(pⱼ)` must be nonzero. This description is Kocay's construction
in [The Configurations `(13₃)`, Figure 2](https://doi.org/10.26493/2590-9770.1327.9ea).

In any faithful realization the four points form a projective frame.
For each pair its named joining line excludes the other two points.
Normalize the frame to `e₁,e₂,e₃,(1,1,1)` and scale each Lᵢ so
that `Lᵢ(pᵢ)=1`. The six closing equations become
`Lᵢ(pⱼ)Lⱼ(pᵢ)=1`. Write the first three line normals as
`(1,a,b),(1/a,1,c),(1/b,1/c,1)`. The fourth normal must be

```text
(1/A, 1/B, 1/C),
A=1+a+b,   B=1+1/a+c,   C=1+1/b+1/c.
```

Its evaluation at `p₄` is one, so `ABC−AB−AC−BC=0`.
Expansion cancels the six single terms and gives
`ac/b+b/(ac)−2=0`. The last expression is precisely the
determinant of the first three normals. Their concurrence would
identify the distinct points `x₁₂,x₁₃,x₂₃`. Thus no faithful
drawing exists over any field.

Delete the adjacent pair `x₁₂,m₁₂`. Reconnect `p₁∈L₂,p₂∈L₁`.
The same normalized frame with the four old lines

```text
L₁=(1,0,1),  L₂=(0,3,−1),  L₃=(1,−3,1),  L₄=(1,3,−2)
```

gives an exact drawing of the reduced graph with the five other joins
and intersections. All incidences and nonincidences are checked in
[the rational replay](verify_four_cut.py). The diagonal
reconnection has four-cycles. The [Lean module](FourCut.lean) checks
the splice equation and the determinant obstruction in normalized
coordinates.
