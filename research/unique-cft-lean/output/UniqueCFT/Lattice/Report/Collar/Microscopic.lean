module

public import UniqueCFT.Lattice.Report.Collar.Scale
public import UniqueCFT.Lattice.Report.Shell

/-! Conditional pattern laws and the raw three-record discrepancy on
the critical state. Every denominator is a positive original cylinder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {S A B : Finset Site}

/-- Observation of the added spins conditional on the pinned ones. -/
def conditional (hd : Disjoint S A) (a : Pattern A) : Law (Pattern S) where
  mass s := cond ν.val s a
  positive s := by
    have hp : 0 < pair ν.val S A s a := by
      have he := pattern_positive ν ((Entropy.split hd rfl).symm (s, a))
      rw [cylinder_split_symm] at he
      exact he
    exact div_pos hp (pattern_positive ν a)
  total := sum_cond ν.val S a (pattern_positive ν a)

lemma loss_defect (hd : Disjoint S A) (B : Finset Site) :
    loss ν.val S A B =
      defect (fun s a b => triple ν.val s a b) (conditional ν hd)
        (fun a b => pair ν.val B A b a) :=
  loss_eq_defect _ _ _ _ _ (fun _ _ => rfl)

/-- Integrate over all values of an additional finite spin record. -/
lemma sum_restricted (S : Finset Site) {E : Set SpinConfiguration}
    (hE : MeasurableSet E) {F : SpinConfiguration → ℝ} (hf : Integrable F ν.val.toMeasure) :
    ∑ x : Pattern S, ∫ σ in E ∩ cylinder x, F σ ∂ν.val.toMeasure =
      ∫ σ in E, F σ ∂ν.val.toMeasure := by
  have hd : Pairwise (Function.onFun Disjoint (fun x : Pattern S => E ∩ cylinder x)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hx hy => h (Eq.trans (Eq.symm hx.2) hy.2)
  have hu : (⋃ x : Pattern S, E ∩ cylinder x) = E := by
    ext σ
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨readPattern S σ, h, rfl⟩⟩
  rw [← integral_iUnion_fintype (fun x : Pattern S => hE.inter (measurableSet_cylinder x))
    hd (fun _ => hf.integrableOn), hu]

/-- Keep a disjoint pair of patterns as one microscopic observation. -/
def joint (hd : Disjoint A S) (a : Pattern A) (s : Pattern S) : Pattern (A ∪ S) :=
  (Entropy.split hd rfl).symm (a, s)

lemma joint_cylinder (hd : Disjoint A S) (a : Pattern A) (s : Pattern S) :
    cylinder (joint hd a s) = cylinder a ∩ cylinder s :=
  cylinder_split_symm hd rfl a s

variable {U : Type*} [Fintype U] (P : Instrument U)

/-- Signed residual before summing the absolute value. -/
def residual (x : Pattern S) (u : U) (y : Pattern B) : ℝ :=
  P.between ν x u y - P.jointPattern ν u x / (P.law ν.val).mass u * P.jointPattern ν u y

theorem residual_sum (hd : Disjoint A S) (a : Pattern A) (u : U) (y : Pattern B) :
    ∑ s : Pattern S, residual ν P (joint hd a s) u y = residual ν P a u y := by
  unfold residual Instrument.between Instrument.jointPattern
  simp_rw [joint_cylinder, Set.inter_right_comm (cylinder a) (cylinder _) (cylinder y)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    sum_restricted ν S ((measurableSet_cylinder a).inter (measurableSet_cylinder y))
      ((P.locality u).integrable ν.val),
    sum_restricted ν S (measurableSet_cylinder a) ((P.locality u).integrable ν.val)]

def localRule (S : Finset Site) (s : Pattern S) : Law U := P.kernel (extendSpin S s)

lemma local_mass (hp : P.sites ⊆ S) (x : Pattern S) (u : U) {σ : SpinConfiguration}
    (hx : σ ∈ cylinder x) :
    (P.kernel σ).mass u = (localRule P S x).mass u := by
  apply (P.locality u).mono hp
  intro i hi
  have hi' := congrFun (show readPattern S σ = x from hx) ⟨i, hi⟩
  simpa [extendSpin, hi, readPattern] using hi'

lemma between_local (hp : P.sites ⊆ S) (x : Pattern S) (u : U) (y : Pattern B) :
    P.between ν x u y = pair ν.val S B x y * (localRule P S x).mass u := by
  unfold Instrument.between
  rw [setIntegral_congr_fun ((measurableSet_cylinder x).inter (measurableSet_cylinder y))
    (g := fun _ => (localRule P S x).mass u) (fun _ h => local_mass P hp x u h.1),
    setIntegral_const, smul_eq_mul]
  rfl

lemma joint_local (hp : P.sites ⊆ S) (x : Pattern S) (u : U) :
    P.jointPattern ν u x =
      ν.val.toMeasure.real (cylinder x) * (localRule P S x).mass u := by
  unfold Instrument.jointPattern
  rw [setIntegral_congr_fun (measurableSet_cylinder x)
    (g := fun _ => (localRule P S x).mass u) (fun _ h => local_mass P hp x u h),
    setIntegral_const, smul_eq_mul]

end UniqueCFT.Report.Collar
end
