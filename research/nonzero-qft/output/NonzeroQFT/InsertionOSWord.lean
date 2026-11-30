module

public import NonzeroQFT.InsertionOSKernel
public import NonzeroQFT.HankelPacket
import Mathlib.Algebra.BigOperators.Fin

/-! The half-step insertion on positive-time monomials in the rotation audit, §7.1. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom

variable {m : FieldMirror} {v : Point 2} {t : ℝ}

/-- Translate a compactly supported probe forward within its half-space. -/
def shift (hv : IsForwardNormal m v) (ht : 0 ≤ t) (f : Probe m) : Probe m :=
  ⟨shiftProbe (t • v) f.val, f.property.1.comp_homeomorph (Homeomorph.subRight (t • v)),
    fun x hx => f.property.2 _ (hv.forward t ht x hx)⟩

/-- Insert one smeared field, translating every old smearing by one step. -/
def insertWord (hv : IsForwardNormal m v) (ht : 0 ≤ t) (b : Probe m) (u : Word m) : Word m :=
  b :: u.map (shift hv ht)

private theorem fin_prod_get {α : Type*} (u : List α) (g : α → ℝ) :
    (∏ i, g (u.get i)) = (u.map g).prod := by
  rw [← Fin.prod_ofFn]
  simp only [List.get_eq_getElem, List.ofFn_getElem_eq_map]

private theorem shift_reflect_shift (hv : IsForwardNormal m v) (t : ℝ) (f : RealTest) :
    shiftProbe (t • v) (m.reflectTest (shiftProbe (t • v) f)) = m.reflectTest f := by
  apply SchwartzMap.ext
  intro x
  simp [map_sub, map_smul, hv.reflected]

/-- A reflection-symmetric smearing placed at the half-step is carried back to
itself by reflection followed by one forward step. -/
theorem midpoint_reflect (hv : IsForwardNormal m v) (η : RealTest) (hη : m.reflectTest η = η) :
    shiftProbe (t • v) (m.reflectTest (shiftProbe ((t / 2) • v) η)) =
      shiftProbe ((t / 2) • v) η := by
  apply SchwartzMap.ext
  intro x
  change η (m.reflect (x - t • v) - (t / 2) • v) = η (x - (t / 2) • v)
  have h : m.reflect (x - t • v) - (t / 2) • v = m.reflect (x - (t / 2) • v) := by
    simp only [map_sub, map_smul, hv.reflected, smul_neg, sub_neg_eq_add]
    rw [add_sub_assoc, ← sub_smul, show t - t / 2 = t / 2 by ring]
  rw [h]
  exact DFunLike.congr_fun hη _

/-- Stationarity moves the insertion from one side of the reflected pairing to the other. -/
theorem kernel_insertWord {μ : FieldLaw} (hT : TranslationInvariantMoments μ)
    (hv : IsForwardNormal m v) (ht : 0 ≤ t) (b : Probe m)
    (hb : shiftProbe (t • v) (m.reflectTest b.val) = b.val) (u w : Word m) :
    kernel μ m (insertWord hv ht b u) w = kernel μ m u (insertWord hv ht b w) := by
  unfold kernel
  congr 1
  let U := insertWord hv ht b u
  let W := insertWord hv ht b w
  let F := Fin.append (fun i => m.reflectTest (U.get i).val) (fun j => (w.get j).val)
  change mixedMoment μ F = mixedMoment μ (Fin.append (fun i => m.reflectTest (u.get i).val)
    (fun j => (W.get j).val))
  rw [← hT _ F (t • v)]
  unfold mixedMoment
  apply integral_congr_ae
  filter_upwards with ω
  simp only [F, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  rw [fin_prod_get U (fun a => ω (shiftProbe (t • v) (m.reflectTest a.val))),
    fin_prod_get w (fun a => ω (shiftProbe (t • v) a.val)),
    fin_prod_get u (fun a => ω (m.reflectTest a.val)),
    fin_prod_get W (fun a => ω a.val)]
  simp only [U, W, insertWord, List.map_cons, List.prod_cons, List.map_map,
    Function.comp_def, shift, shift_reflect_shift hv, hb]
  ring

/-- The `N` insertions occur in order at the half-step and its first `N-1`
translates, followed by the original word translated `N` times. -/
theorem iterate_insertWord (hv : IsForwardNormal m v) (ht : 0 ≤ t) (b : Probe m)
    (N : ℕ) (u : Word m) :
    (insertWord hv ht b)^[N] u =
      ((List.range N).map fun j => (shift hv ht)^[j] b) ++ u.map ((shift hv ht)^[N]) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [insertWord, List.map_append, List.map_map, List.range_succ_eq_map, List.map_cons,
      Function.iterate_zero_apply, List.cons_append, Function.comp_def, Function.iterate_succ_apply']
    rw [show (shift hv ht)^[n + 1] = (fun x => shift hv ht ((shift hv ht)^[n] x)) from
      funext (Function.iterate_succ_apply' _ n)]

/-- Repeated shifts by one time step translate a smearing by the full normal displacement. -/
theorem iterate_shift_val (hv : IsForwardNormal m v) (ht : 0 ≤ t) (N : ℕ) (f : Probe m) :
    ((shift hv ht)^[N] f).val = shiftProbe (((N : ℝ) * t) • v) f.val := by
  induction N with
  | zero =>
    apply SchwartzMap.ext
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change shiftProbe (t • v) (((shift hv ht)^[n] f).val) = _
    rw [ih]
    apply SchwartzMap.ext
    intro x
    simp only [shiftProbe_apply, sub_sub, Nat.cast_succ, add_mul, one_mul, add_smul, add_comm]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
