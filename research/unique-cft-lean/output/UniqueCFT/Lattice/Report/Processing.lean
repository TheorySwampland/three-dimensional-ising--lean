module

public import UniqueCFT.Lattice.Report.Shell
import Mathlib.Tactic.Ring

/-! Local randomization cannot increase a conditional independence
defect when the conditioning report is left unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Instrument

open MeasureTheory QFTModel.Ising3D
open Entropy (Pattern cylinder readPattern measurableSet_cylinder)
open scoped Classical

variable {U V : Type*} [Fintype U] [Fintype V] {s t : Finset Site}
  (ν : CriticalState) (P : Instrument U) (Q : Instrument V)

/-- A finite support is enough to represent a report as a spin rule. -/
theorem exists_onPattern (h : P.sites ⊆ s) :
    ∃ T : Pattern s → Law U, (onPattern T).kernel = P.kernel := by
  refine ⟨fun x => P.kernel (Mixing.extendSpin s x), ?_⟩
  have he : (fun σ => P.kernel (Mixing.extendSpin s (readPattern s σ))) = P.kernel := by
    funext σ
    apply P.kernel_eq
    intro i hi
    simp [Mixing.extendSpin, h hi, readPattern]
  exact he

theorem sum_cylinder_inter (s : Finset Site) (y : Pattern t) {f : SpinConfiguration → ℝ}
    (hf : Integrable f ν.val.toMeasure) :
    ∑ x : Pattern s, ∫ σ in cylinder x ∩ cylinder y, f σ ∂ν.val.toMeasure =
      ∫ σ in cylinder y, f σ ∂ν.val.toMeasure := by
  have hd : Pairwise (Function.onFun Disjoint (fun x : Pattern s => cylinder x ∩ cylinder y)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hx hy => h (Eq.trans (Eq.symm hx.1) hy.1)
  have hu : (⋃ x : Pattern s, cylinder x ∩ cylinder y) = cylinder y := by
    ext σ
    exact ⟨fun h => (Set.mem_iUnion.mp h).choose_spec.2,
      fun h => Set.mem_iUnion.mpr ⟨readPattern s σ, rfl, h⟩⟩
  rw [← integral_iUnion_fintype
    (fun x : Pattern s => (measurableSet_cylinder x).inter (measurableSet_cylinder y)) hd
    (fun _ => hf.integrableOn), hu]

theorem withPattern_onPattern (T : Pattern s → Law U) (y : Pattern t) (v : V) (u : U) :
    withPattern ν (onPattern T) Q y v u =
      ∑ x, (T x).mass u * Q.between ν x v y := by
  let F := (onPattern T).together Q
  unfold withPattern jointPattern
  rw [← sum_cylinder_inter ν s y ((F.locality (u, v)).integrable ν.val)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [between, ← integral_const_mul]
  apply setIntegral_congr_fun ((measurableSet_cylinder x).inter (measurableSet_cylinder y))
  intro σ hσ
  change (T (readPattern s σ)).mass u * (Q.kernel σ).mass v = _
  rw [show readPattern s σ = x from hσ.1]

theorem together_onPattern_mass (T : Pattern s → Law U) (u : U) (v : V) :
    (((onPattern T).together Q).law ν.val).mass (u, v) =
      ∑ x, (T x).mass u * Q.jointPattern ν v x := by
  rw [← joint_given]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (microscopic ν s).mass x * ((T x).mass u * (Q.given ν s x).mass v) = _
  rw [mul_left_comm, given_mass]
  rfl

/-- The first report is obtained using only its own pattern and a
private coin. The second report can depend on arbitrary sites. -/
theorem reportDefect_onPattern_le (T : Pattern s → Law U) (t : Finset Site) :
    reportDefect ν (onPattern T) Q t ≤ spinDefect ν Q s t := by
  rw [reportDefect_eq, spinDefect_eq]
  simp_rw [withPattern_onPattern, together_onPattern_mass,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _) ?_
  conv_lhs =>
    arg 2
    ext y
    rw [Finset.sum_comm]
    arg 2
    ext v
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun v _ => ?_
  have he (u : U) :
      (T x).mass u * Q.between ν x v y -
        Q.jointPattern ν v y / (Q.law ν.val).mass v *
          ((T x).mass u * Q.jointPattern ν v x) =
      (T x).mass u * (Q.between ν x v y -
        Q.jointPattern ν v x / (Q.law ν.val).mass v * Q.jointPattern ν v y) := by ring
  simp only [he, abs_mul, abs_of_pos (Law.positive _ _), ← Finset.sum_mul, Law.total,
    one_mul, le_refl]

theorem reportDefect_le (h : P.sites ⊆ s) (t : Finset Site) :
    reportDefect ν P Q t ≤ spinDefect ν Q s t := by
  obtain ⟨T, hT⟩ := P.exists_onPattern h
  simpa only [reportDefect_eq, withPattern, jointPattern, together, law, hT] using
    reportDefect_onPattern_le ν Q T t

theorem spinDefect_comm (s t : Finset Site) :
    spinDefect ν P s t = spinDefect ν P t s := by
  rw [spinDefect_eq, spinDefect_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun u _ => ?_
  rw [between, between, Set.inter_comm (cylinder x)]
  congr 2
  ring

/-- Two separate observations suffice. Only the second estimate has
to use a larger inner spin record. -/
theorem shell_reconstruction_of_spins {s' : Finset Site} (h : P.sites ⊆ s')
    (s t : Finset Site) :
    ((microscopic ν s).pair (microscopic ν t)).mean
        (fun z => |Report.kernel ν s t z -
          (separate (P.given ν s) (Q.given ν t) z).mean (observedDensity ν P Q)|) ≤
      spinDefect ν P s t + spinDefect ν Q s' t :=
  (shell_reconstruction ν P Q s t).trans (add_le_add_right (reportDefect_le ν P Q h t) _)

end UniqueCFT.Report.Instrument
end
