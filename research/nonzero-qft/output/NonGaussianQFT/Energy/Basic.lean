module

public import NonzeroQFT.SelectionSymmetry
public import NonzeroQFT.SelectionMMS

/-! Finitely supported real sources and test potentials on the cubic lattice.
The inverse energy is defined variationally, so neither an infinite matrix
inverse nor a choice of Fourier representative is part of the definition. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

abbrev Profile := Site →₀ ℝ

def shift (z : Site) : Profile ≃ₗ[ℝ] Profile := Finsupp.domLCongr (Equiv.addRight z)

def mirror (i : Fin 3) : Profile ≃ₗ[ℝ] Profile := Finsupp.domLCongr (reflectSite i)

@[simp] theorem shift_apply (z : Site) (u : Profile) (x : Site) :
    shift z u x = u (x - z) := by simp [shift, Finsupp.domLCongr_apply, sub_eq_add_neg]

@[simp] theorem mirror_apply (i : Fin 3) (u : Profile) (x : Site) :
    mirror i u x = u (reflectSite i x) := by simp [mirror, Finsupp.domLCongr_apply]; rfl

/-- Pair a finitely supported source with an arbitrary function. -/
def applySum (w : Site → ℝ) : Profile →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ w

theorem applySum_eq (w : Site → ℝ) (u : Profile) :
    applySum w u = ∑ x ∈ u.support, u x * w x := by
  simp [applySum, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

/-- Counting measure as a bilinear pairing. -/
def dot : LinearMap.BilinForm ℝ Profile :=
  Finsupp.linearCombination ℝ (fun x : Site => Finsupp.lapply x)

theorem dot_eq (u v : Profile) : dot u v = ∑ x ∈ u.support, u x * v x := by
  simp [dot, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, smul_eq_mul]

/-- The translation invariant spin covariance. -/
def cov (ν : CriticalState) : LinearMap.BilinForm ℝ Profile :=
  Finsupp.linearCombination ℝ fun x => applySum (fun y => spinCorrelation ν (y - x))

theorem cov_eq (ν : CriticalState) (u v : Profile) :
    cov ν u v = ∑ x ∈ u.support, ∑ y ∈ v.support, u x * v y * spinCorrelation ν (y - x) := by
  simp only [cov, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, applySum_eq, Finset.mul_sum, mul_assoc]

def gradientSq (v : Profile) : ℝ :=
  ∑ i : Fin 3, dot (shift (Pi.single i 1) v - v) (shift (Pi.single i 1) v - v)

def cost (r : ℕ) (v : Profile) : ℝ := dot v v + (r : ℝ) ^ 2 * gradientSq v

/-- Single-scale comparison with the massive lattice Laplacian,
in a form testing only finite vectors. -/
def HasEnergyBound (ν : CriticalState) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → ∀ u v : Profile,
    2 * dot u v - cov ν u u ≤ C * cost r v / boxSusceptibility ν r

def energy (ν : CriticalState) (v : Profile) : ℝ :=
  ⨆ u : Profile, 2 * dot u v - cov ν u u

/-- Polarization of the inverse covariance. -/
def cross (ν : CriticalState) (u v : Profile) : ℝ :=
  (energy ν (u + v) - energy ν (u - v)) / 4

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
