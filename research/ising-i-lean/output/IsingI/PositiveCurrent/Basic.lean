module

public import NonGaussianQFT.Current.Expansion
public import NonGaussianQFT.Current.LabelSum
public import NonGaussianQFT.Deletion.DSSInfluence

/-! Field and replica observables on a finite labelled graph. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def fieldCoupling (g : Graph V E) (u v : V) : ℝ :=
  ∑ e ∈ g.edges Finset.univ, if v = g.right e then
    (if u = g.left e then g.coupling e else 0) else 0

def fieldMean (g : Graph V E) (f : V → ℝ) (h : ℝ) : ℝ :=
  ∑ i, f i * DSS.mean g.fieldCoupling (fun j => h * f j) i

def fieldCov (g : Graph V E) (f : V → ℝ) (h : ℝ) (i j : V) : ℝ :=
  DSS.correlation g.fieldCoupling (fun x => h * f x) i j -
    DSS.mean g.fieldCoupling (fun x => h * f x) i *
    DSS.mean g.fieldCoupling (fun x => h * f x) j

def spinAvg (F : (V → Bool) → ℝ) : ℝ :=
  (∑ σ, F σ) / (2 : ℝ) ^ Fintype.card V

def fieldY (D : Finset V) (f : V → ℝ) (σ : V → Bool) : ℝ :=
  ∑ i ∈ D, f i * DSS.sgn (σ i)

def fieldWeight (g : Graph V E) (D : Finset V) (f : V → ℝ) (t h : ℝ)
    (σ : V → Bool) : ℝ :=
  Real.exp ((∑ e ∈ g.edges D, t * g.coupling e * DSS.sgn (σ (g.left e)) *
    DSS.sgn (σ (g.right e))) + h * fieldY D f σ)

def repMoment (g : Graph V E) (f : V → ℝ) (h : ℝ) (n : ℕ) (D : Finset V) : ℝ :=
  spinAvg fun σ => g.fieldWeight D f 2 (2*h) σ * fieldY D f σ ^ n

def repPair (g : Graph V E) (f : V → ℝ) (i j : V) (D : Finset V) : ℝ :=
  if i ∈ D ∧ j ∈ D then
    spinAvg fun σ => g.fieldWeight D f 2 0 σ * (DSS.sgn (σ i) * DSS.sgn (σ j))
  else 0

def domainCorr (g : Graph V E) (i j : V) (D : Finset V) : ℝ :=
  if i ∈ D ∧ j ∈ D then g.corr D i j else 0

def domainDeficit (g : Graph V E) (f : V → ℝ) (D : Finset V) : ℝ :=
  3 * bilinearSum D f (g.corr D)^2 - g.fourthMoment D D f

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
