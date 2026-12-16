module

public import IsingI.PositiveCurrent.Component

/-! Identities connecting independent Ising replicas and subset convolution. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def repMass (g : Graph V E) (f : V → ℝ) (h : ℝ) : Finset V → ℝ :=
  conv (g.repMoment f h 0) (g.repMoment f 0 0)

structure ReplicaIdentity (g : Graph V E) (f : V → ℝ) : Prop where
  mean (h : ℝ) :
    conv (g.repMoment f h 1) (g.repMoment f 0 0) Finset.univ =
      g.repMass f h Finset.univ * g.fieldMean f h
  cov (h : ℝ) (i j : V) :
    2 * conv (g.repMoment f h 0) (g.repPair f i j) Finset.univ =
      g.repMass f h Finset.univ * g.fieldCov f h i j
  pair (i j : V) (D : Finset V) :
    2 * conv (g.repMoment f 0 0) (g.repPair f i j) D =
      g.repMass f 0 D * g.domainCorr i j D
  fourth (D : Finset V) :
    4 * (conv (g.repMoment f 0 4) (g.repMoment f 0 0) D -
      3 * conv (g.repMoment f 0 2) (g.repMoment f 0 2) D) =
      g.repMass f 0 D * g.domainDeficit f D

structure ComponentIdentity (g : Graph V E) (f : V → ℝ) : Prop where
  first (h : ℝ) :
    g.repMoment f h 1 = conv (g.connMoment f h 1) (g.repMoment f h 0)
  second :
    g.repMoment f 0 2 = conv (g.connMoment f 0 2) (g.repMoment f 0 0)
  fourth :
    g.repMoment f 0 4 = conv (g.connMoment f 0 4) (g.repMoment f 0 0) +
      (3 : ℝ) • conv (g.connMoment f 0 2) (g.repMoment f 0 2)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
