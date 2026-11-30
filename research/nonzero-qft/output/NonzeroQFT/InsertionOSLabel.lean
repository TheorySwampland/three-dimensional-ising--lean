module

public import NonzeroQFT.InsertionOSWord
public import NonzeroQFT.InsertionRowGeometry
public import NonzeroQFT.HankelBump
import NonzeroQFT.RegularityMoment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! Reflected chain and endpoint labels for the moment of an iterated insertion. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom

variable {m : FieldMirror} {v : Point 2} {t : ℝ}

/-- The factors of the iterated word on either side of the reflection plane. The
second index is zero for the reflected factors and one for the original factors. -/
def chainTest (hv : IsForwardNormal m v) (ht : 0 ≤ t) (b : Probe m) (u : Word m) (N : ℕ)
    (a : Fin (N + u.length) × Fin 2) : RealTest :=
  let p := Fin.append (fun j : Fin N ↦ ((shift hv ht)^[j.val] b).val)
    (fun j : Fin u.length ↦ ((shift hv ht)^[N] (u.get j)).val) a.1
  if a.2 = 0 then m.reflectTest p else p

/-- The insertion factors in increasing order of their normal coordinates. The
reflected copy runs from the farthest to the nearest, followed by the positive copy. -/
def chainEmbedding (N k : ℕ) : Fin (2 * N) ↪ (Fin (N + k) × Fin 2) where
  toFun q := if h : q.val < N then
    (⟨N - 1 - q.val, by omega⟩, 0) else (⟨q.val - N, by omega⟩, 1)
  inj' := by
    intro q r h
    by_cases hq : q.val < N <;> by_cases hr : r.val < N <;> simp [hq, hr] at h
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)

theorem chainEmbedding_apply_lt (N k : ℕ) (q : Fin (2 * N)) (hq : q.val < N) :
    chainEmbedding N k q = (⟨N - 1 - q.val, by omega⟩, 0) := by
  simp [chainEmbedding, hq]

theorem chainEmbedding_apply_ge (N k : ℕ) (q : Fin (2 * N)) (hq : N ≤ q.val) :
    chainEmbedding N k q = (⟨q.val - N, by omega⟩, 1) := by
  simp [chainEmbedding, not_lt.mpr hq]

/-- The reflected moment of the iterated word is the ordinary joint moment with
the chain and endpoint factors in their two labeled copies. -/
theorem kernel_iterate_insertWord_eq_integral (μ : FieldLaw) (hv : IsForwardNormal m v)
    (ht : 0 ≤ t) (b : Probe m) (u : Word m) (N : ℕ) :
    kernel μ m ((insertWord hv ht b)^[N] u) ((insertWord hv ht b)^[N] u) =
      ((∫ ω, ∏ a : Fin (N + u.length) × Fin 2, ω (chainTest hv ht b u N a)
        ∂μ.toMeasure : ℝ) : ℂ) := by
  let W : Word m := ((List.range N).map (fun j ↦ (shift hv ht)^[j] b)) ++ u.map ((shift hv ht)^[N])
  let p : Fin (N + u.length) → RealTest :=
    Fin.append (fun j : Fin N ↦ ((shift hv ht)^[j.val] b).val)
      (fun j : Fin u.length ↦ ((shift hv ht)^[N] (u.get j)).val)
  have hp : List.ofFn p = W.map (fun a ↦ a.val) := by
    simp only [p, W, List.ofFn_fin_append, List.map_append, List.map_map]
    congr 1
    · apply List.ext_getElem
      · simp
      · intro j hj hj'
        simp [Function.comp_def]
    · simpa only [List.get_eq_getElem, Function.comp_def] using
        List.ofFn_getElem_eq_map u (fun a : Probe m ↦ ((shift hv ht)^[N] a).val)
  have hprod (g : RealTest → ℝ) :
      (∏ i : Fin W.length, g (W.get i).val) = ∏ i, g (p i) := by
    rw [← Fin.prod_ofFn, ← Fin.prod_ofFn]
    congr 1
    calc
      _ = W.map (fun a : Probe m ↦ g a.val) := by
        simpa only [List.get_eq_getElem] using List.ofFn_getElem_eq_map W (fun a : Probe m ↦ g a.val)
      _ = (List.ofFn p).map g := by simp only [hp, List.map_map, Function.comp_def]
      _ = _ := List.map_ofFn
  rw [iterate_insertWord]
  change kernel μ m W W = _
  unfold kernel mixedMoment
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  rw [Fintype.prod_prod_type_right, Fin.prod_univ_two,
    hprod (fun g ↦ ω (m.reflectTest g)), hprod (fun g ↦ ω g)]
  simp [chainTest, p]

/-- The insertion factors are unit bumps on the row centered at the reflection
plane, with spacing `t` and first center `((1/2 - N) * t) • v`. -/
theorem chainTest_isUnitBumpAt (hv : IsForwardNormal m v) (ht : 0 ≤ t) (b : Probe m)
    (u : Word m) (N : ℕ) (hiso : Isometry m.reflect) {ε : ℝ}
    (hb : IsUnitBumpAt b.val ((t / 2) • v) ε) (q : Fin (2 * N)) :
    IsUnitBumpAt (chainTest hv ht b u N (chainEmbedding N u.length q))
      (insertionRowCenter (((1 / 2 - (N : ℝ)) * t) • v) v t q) ε := by
  have hs (j : Fin N) : IsUnitBumpAt ((shift hv ht)^[j.val] b).val
      (((j.val : ℝ) * t + t / 2) • v) ε := by
    rw [iterate_shift_val]
    simpa only [← add_smul, add_comm] using hb.shift (((j.val : ℝ) * t) • v)
  by_cases hq : q.val < N
  · let j : Fin N := ⟨N - 1 - q.val, by omega⟩
    rw [chainEmbedding_apply_lt N u.length q hq]
    change IsUnitBumpAt (chainTest hv ht b u N (j.castAdd u.length, 0)) _ ε
    have hj : (j.val : ℝ) = (N : ℝ) - 1 - q.val := by
      simp only [j, Nat.cast_sub (show q.val ≤ N - 1 by omega),
        Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
    have hc : insertionRowCenter (((1 / 2 - (N : ℝ)) * t) • v) v t q =
        m.reflect (((j.val : ℝ) * t + t / 2) • v) := by
      rw [insertionRowCenter, ← add_smul, map_smul, hv.reflected, smul_neg, ← neg_smul, hj]
      congr 1
      ring
    rw [hc]
    simpa only [chainTest, Prod.fst, Prod.snd, Fin.append_left, ite_true] using
      IsUnitBumpAt.reflect_of_isometry hiso (hs j)
  · let j : Fin N := ⟨q.val - N, by omega⟩
    have hq' : N ≤ q.val := Nat.le_of_not_lt hq
    rw [chainEmbedding_apply_ge N u.length q hq']
    change IsUnitBumpAt (chainTest hv ht b u N (j.castAdd u.length, 1)) _ ε
    have hj : (j.val : ℝ) = (q.val : ℝ) - N := by
      simp only [j, Nat.cast_sub hq']
    have hc : insertionRowCenter (((1 / 2 - (N : ℝ)) * t) • v) v t q =
        (((j.val : ℝ) * t + t / 2) • v) := by
      rw [insertionRowCenter, ← add_smul, hj]
      congr 1
      ring
    rw [hc]
    simpa only [chainTest, Prod.fst, Prod.snd, Fin.append_left,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using hs j

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
