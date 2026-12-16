module

public import UniqueCFT.Geometry.Sector.Region
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Analysis.Modular.Logarithm.Monotone
public import UniqueCFT.Analysis.Modular.Logarithm.Derivative
import Mathlib.Tactic.Positivity

/-! Physical scalar readings, using the finite first absolute moment
of the modular logarithm. No operator domain is required at intermediate
cuts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Geometry.Wedge Geometry.Sector Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N P Q : VonNeumannAlgebra H} {G : Ground H} {F F' : Profile}

open Classical in
def value (Ω ξ : H) (M : VonNeumannAlgebra H) : ℝ :=
  if h : StandardAt M Ω then entropy (standard h.1 h.2) ξ / (2 * π) else 0

def reading (G : Ground H) (ξ : H) (F : Profile) : ℝ :=
  value G.vacuum ξ (G.net.alg (cone F))

def truncated (G : Ground H) (ξ : H) (F : Profile) (b : ℝ) : ℝ :=
  value G.vacuum ξ (G.net.alg (sector F b))

structure Regular (Ω ξ : H) (M : VonNeumannAlgebra H) : Prop where
  standardAt : StandardAt M Ω
  finite : IntegrableOn (gap (standard standardAt.1 standardAt.2) ξ) (Ioi 0)

def Admits (G : Ground H) (ξ : H) (F : Profile) : Prop :=
  Regular G.vacuum ξ (G.net.alg (cone F))

theorem value_eq (h : StandardAt M Ω) (ξ : H) :
    value Ω ξ M = entropy (standard h.1 h.2) ξ / (2 * π) := by
  rw [value,dite_eq_left h]

theorem Regular.derivative (h : Regular Ω ξ M) :
    HasDerivAt (fun t : ℝ => ⟪ξ,boostAt Ω M (Real.exp t) ξ⟫_ℂ)
      (Complex.I * ((value Ω ξ M : ℝ) : ℂ)) 0 := by
  simp_rw [boostAt_eq h.standardAt, Real.log_exp,value_eq h.standardAt]
  exact hasDerivAt_motion _ _ h.finite

theorem Regular.mono (h : Regular Ω ξ M) (k : Regular Ω ξ N) (hm : M ≤ N) :
    value Ω ξ M ≤ value Ω ξ N := by
  rw [value_eq h.standardAt,value_eq k.standardAt]
  exact div_le_div_of_nonneg_right (entropy_mono (localSpace_mono hm Ω) h.finite k.finite)
    (by positivity)

theorem Regular.between (h : Regular Ω ξ M) (k : Regular Ω ξ N)
    (hp : M ≤ P) (hq : P ≤ N) : Regular Ω ξ P := by
  have ha : Cyclic P Ω := by
    intro x
    apply closure_mono _ (h.standardAt.1 x)
    rintro _ ⟨Y,rfl⟩
    exact ⟨⟨Y.val,hp Y.property⟩,rfl⟩
  have hb : Cyclic P.commutant Ω := by
    intro x
    apply closure_mono _ (k.standardAt.2 x)
    rintro _ ⟨Y,rfl⟩
    have hc : Y.val ∈ P.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun B hB =>
      VonNeumannAlgebra.mem_commutant_iff.mp Y.property B (hq hB)
    exact ⟨⟨Y.val,hc⟩,rfl⟩
  exact ⟨⟨ha,hb⟩,integrable_gap_of_bounds
    (S₀ := standard h.standardAt.1 h.standardAt.2)
    (S₁ := standard k.standardAt.1 k.standardAt.2)
    (T := standard ha hb) (localSpace_mono hp Ω)
    (localSpace_mono hq Ω) h.finite k.finite⟩

theorem Admits.anti (h : Admits G ξ F) (k : Admits G ξ F') (hle : F ≤ F') :
    reading G ξ F' ≤ reading G ξ F :=
  Regular.mono k h (G.net.mono (cone_anti hle))

theorem Admits.between (h : Admits G ξ F) (k : Admits G ξ F')
    {f : Profile} (h₀ : F ≤ f) (h₁ : f ≤ F') : Admits G ξ f :=
  Regular.between k h (G.net.mono (cone_anti h₁)) (G.net.mono (cone_anti h₀))

end UniqueCFT.Entropy.Sector
end
