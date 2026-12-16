module

public import NonGaussianQFT.Current.Ratio
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic.Tauto

/-!
# Positive association in the choice of agreement sites

The two induced graphs may differ, and either may include fixed sites.
This covers two free replicas and a folded graph with a fixed mirror.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped FinsetFamily
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

section Powerset

variable {V : Type*} [DecidableEq V]

private lemma powerset_infs (D : Finset V) : D.powerset ⊼ D.powerset = D.powerset := by
  ext S
  rw [Finset.mem_infs]
  constructor
  · rintro ⟨A, hA, B, _, rfl⟩
    exact Finset.mem_powerset.mpr (le_trans inf_le_left (Finset.mem_powerset.mp hA))
  · intro hS
    exact ⟨S, hS, S, hS, inf_idem S⟩

private lemma powerset_sups (D : Finset V) : D.powerset ⊻ D.powerset = D.powerset := by
  ext S
  rw [Finset.mem_sups]
  constructor
  · rintro ⟨A, hA, B, hB, rfl⟩
    exact Finset.mem_powerset.mpr (sup_le (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB))
  · intro hS
    exact ⟨S, hS, S, hS, sup_idem S⟩

/-- Nonnegative increasing tests are positively correlated on a finite powerset. -/
lemma powerset_positive (D : Finset V) (μ f k : Finset V → ℝ)
    (hμ : ∀ S, 0 ≤ μ S) (h : ∀ S T, μ S * μ T ≤ μ (S ∩ T) * μ (S ∪ T))
    (hf : ∀ S, 0 ≤ f S) (hk : ∀ S, 0 ≤ k S) (mf : Monotone f) (mk : Monotone k) :
    (∑ S ∈ D.powerset, μ S * f S) * (∑ S ∈ D.powerset, μ S * k S) ≤
      (∑ S ∈ D.powerset, μ S) * ∑ S ∈ D.powerset, μ S * (f S * k S) := by
  have hab (S T : Finset V) :
      μ S * f S * (μ T * k T) ≤ μ (S ⊓ T) * (μ (S ⊔ T) * (f (S ⊔ T) * k (S ⊔ T))) := by
    rw [mul_mul_mul_comm, ← mul_assoc (μ (S ⊓ T))]
    exact mul_le_mul (h S T) (mul_le_mul (mf le_sup_left) (mk le_sup_right)
      (hk T) (hf _)) (mul_nonneg (hf S) (hk T)) (mul_nonneg (hμ _) (hμ _))
  simpa only [powerset_infs, powerset_sups] using
    four_functions_theorem (fun S => μ S * f S) (fun S => μ S * k S) μ
      (fun S => μ S * (f S * k S)) (fun S => mul_nonneg (hμ S) (hf S))
      (fun S => mul_nonneg (hμ S) (hk S)) hμ
      (fun S => mul_nonneg (hμ S) (mul_nonneg (hf S) (hk S))) hab D.powerset D.powerset

/-- Increasing and decreasing tests are negatively correlated. -/
lemma powerset_negative (D : Finset V) (μ f k : Finset V → ℝ)
    (hμ : ∀ S, 0 ≤ μ S) (h : ∀ S T, μ S * μ T ≤ μ (S ∩ T) * μ (S ∪ T))
    (hf : ∀ S, 0 ≤ f S) (hk : ∀ S, 0 ≤ k S) (mf : Monotone f) (mk : Antitone k) :
    (∑ S ∈ D.powerset, μ S) * (∑ S ∈ D.powerset, μ S * (f S * k S)) ≤
      (∑ S ∈ D.powerset, μ S * k S) * ∑ S ∈ D.powerset, μ S * f S := by
  have hab (S T : Finset V) :
      μ S * (μ T * (f T * k T)) ≤ μ (S ⊓ T) * k (S ⊓ T) * (μ (S ⊔ T) * f (S ⊔ T)) := by
    rw [← mul_assoc, mul_mul_mul_comm (μ (S ⊓ T)), mul_comm (f T)]
    exact mul_le_mul (h S T) (mul_le_mul (mk inf_le_right) (mf le_sup_right)
      (hf T) (hk _)) (mul_nonneg (hk T) (hf T)) (mul_nonneg (hμ _) (hμ _))
  simpa only [powerset_infs, powerset_sups] using
    four_functions_theorem μ (fun S => μ S * (f S * k S)) (fun S => μ S * k S)
      (fun S => μ S * f S) hμ (fun S => mul_nonneg (hμ S) (mul_nonneg (hf S) (hk S)))
      (fun S => mul_nonneg (hμ S) (hk S)) (fun S => mul_nonneg (hμ S) (hf S))
      hab D.powerset D.powerset

end Powerset

variable {V E E' : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype E'] [DecidableEq E']
variable (g : Graph V E) (h : Graph V E') (D L R : Finset V)

/-- Sector mass with shared domain `D`, fixed first sites `L` and fixed second sites `R`. -/
def sectorWeight (S : Finset V) : ℝ :=
  g.Z (S ∪ L) 0 * h.Z (D \ S ∪ R) 0

lemma sectorWeight_pos (S : Finset V) : 0 < sectorWeight g h D L R S :=
  mul_pos (g.Z_pos _) (h.Z_pos _)

lemma sectorWeight_lattice (S T : Finset V) :
    sectorWeight g h D L R S * sectorWeight g h D L R T ≤
      sectorWeight g h D L R (S ∩ T) * sectorWeight g h D L R (S ∪ T) := by
  have hg := g.Z_logSupermodular (S ∪ L) (T ∪ L)
  have hh := h.Z_logSupermodular (D \ S ∪ R) (D \ T ∪ R)
  rw [← Finset.inter_union_distrib_right,
    show (S ∪ L) ∪ (T ∪ L) = S ∪ T ∪ L by ext; simp] at hg
  rw [← Finset.inter_union_distrib_right, ← Finset.sdiff_union_distrib,
    show (D \ S ∪ R) ∪ (D \ T ∪ R) = D \ (S ∩ T) ∪ R by ext; simp; tauto,
    mul_comm (h.Z (D \ (S ∪ T) ∪ R) 0)] at hh
  unfold sectorWeight
  rw [mul_mul_mul_comm, mul_mul_mul_comm (g.Z (S ∩ T ∪ L) 0)]
  exact mul_le_mul hg hh (mul_nonneg (h.Z_pos _).le (h.Z_pos _).le)
    (mul_nonneg (g.Z_pos _).le (g.Z_pos _).le)

lemma sector_positive (f k : Finset V → ℝ)
    (hf : ∀ S, 0 ≤ f S) (hk : ∀ S, 0 ≤ k S) (mf : Monotone f) (mk : Monotone k) :
    (∑ S ∈ D.powerset, sectorWeight g h D L R S * f S) *
      (∑ S ∈ D.powerset, sectorWeight g h D L R S * k S) ≤
      (∑ S ∈ D.powerset, sectorWeight g h D L R S) *
      ∑ S ∈ D.powerset, sectorWeight g h D L R S * (f S * k S) :=
  powerset_positive D _ _ _ (fun S => (sectorWeight_pos g h D L R S).le)
    (sectorWeight_lattice g h D L R) hf hk mf mk

lemma sector_negative (f k : Finset V → ℝ)
    (hf : ∀ S, 0 ≤ f S) (hk : ∀ S, 0 ≤ k S) (mf : Monotone f) (mk : Antitone k) :
    (∑ S ∈ D.powerset, sectorWeight g h D L R S) *
      (∑ S ∈ D.powerset, sectorWeight g h D L R S * (f S * k S)) ≤
      (∑ S ∈ D.powerset, sectorWeight g h D L R S * k S) *
      ∑ S ∈ D.powerset, sectorWeight g h D L R S * f S :=
  powerset_negative D _ _ _ (fun S => (sectorWeight_pos g h D L R S).le)
    (sectorWeight_lattice g h D L R) hf hk mf mk

end UniqueCFT.Mixing

end
