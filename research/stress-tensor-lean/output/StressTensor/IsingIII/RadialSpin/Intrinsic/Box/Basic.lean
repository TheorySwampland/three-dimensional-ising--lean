module

public import UniqueCFT.Geometry.Generator
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An open set of ordered exterior configurations. Clearing positive
denominators and cancelling the common scale in the two column differences
gives polynomial conditions extending to scale zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory UniqueCFT
open Filter Set
open scoped Topology

def boxDenom (r : ℝ) (x : Point 2) : ℝ :=
  (r - x 1) ^ 2 + x 0 ^ 2 + x 2 ^ 2

def box (n : ℕ) : Set (Config 2 n) :=
  {Y | (∀ i, 2 < -(Y i 0)) ∧ ∀ i j, i < j →
    -(Y i 0) < -(Y j 0) ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      (r - Y j 1) * boxDenom r (Y i) < (r - Y i 1) * boxDenom r (Y j) ∧
      -(Y i 0) * boxDenom r (Y j) < -(Y j 0) * boxDenom r (Y i)}

variable {n : ℕ} {Y : Config 2 n}

theorem box_time (hY : Y ∈ box n) (i : Fin n) : 2 < -(Y i 0) := hY.1 i

theorem box_strictMono (hY : Y ∈ box n) : StrictMono (fun i => -(Y i 0)) :=
  fun _ _ hij => (hY.2 _ _ hij).1

theorem box_injective (hY : Y ∈ box n) : Function.Injective Y :=
  fun _ _ h => (box_strictMono hY).injective (congrArg (fun x : Point 2 => -(x 0)) h)

theorem box_sqLength (x : Point 2) : sqLength x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp only [sq]
  exact Fin.sum_univ_three (fun i : Fin 3 => x i * x i)

theorem box_radius (hY : Y ∈ box n) (i : Fin n) : 1 < radius (Y i) := by
  have h := box_time hY i
  have he := (radius_sq (Y i)).trans (box_sqLength (Y i))
  have hr : 0 ≤ radius (Y i) := Real.sqrt_nonneg _
  nlinarith only [h, he, hr, sq_nonneg (Y i 1), sq_nonneg (Y i 2)]

private theorem open_scales {p : Config 2 n → ℝ → Prop}
    (hp : IsOpen {z : Config 2 n × ℝ | p z.1 z.2}) :
    IsOpen {Y | ∀ r ∈ Icc (0 : ℝ) 1, p Y r} := by
  refine isOpen_iff_mem_nhds.mpr fun Y hY => ?_
  have hs : ({Y} : Set (Config 2 n)) ×ˢ Icc (0 : ℝ) 1 ⊆ {z | p z.1 z.2} := by
    rintro ⟨Z, r⟩ ⟨(rfl : Z = Y), hr⟩
    exact hY r hr
  obtain ⟨U, V, ho, _, hU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hp hs
  exact mem_of_superset (ho.mem_nhds (hU (mem_singleton Y)))
    fun _ hx r hr => hUV (mk_mem_prod hx (hV hr))

theorem isOpen_box (n : ℕ) : IsOpen (box n) := by
  rw [box, ofPred_and]
  refine IsOpen.inter ?_ ?_
  · rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  rw [ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  rw [ofPred_forall]
  refine isOpen_iInter_of_finite fun j => ?_
  rw [ofPred_forall]
  refine isOpen_iInter_of_finite fun _ => ?_
  rw [ofPred_and]
  refine IsOpen.inter (isOpen_lt (by fun_prop) (by fun_prop)) (open_scales ?_)
  rw [ofPred_and]
  unfold boxDenom
  exact IsOpen.inter (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))

/-- Every strictly ordered choice of times in the reference interval
gives a point of the open set. -/
theorem mem_box_of_ordered {a : Fin n → ℝ} (ha : StrictMono a) (hb : ∀ i, a i ∈ Ioo 2 3) :
    (fun i => ![-a i, -4, 0]) ∈ box n := by
  have h₂ (t : ℝ) : (![-t, -4, 0] : Point 2) 2 = 0 := rfl
  simp only [box, mem_ofPred_eq, boxDenom, Matrix.cons_val_zero, Matrix.cons_val_one,
    h₂, neg_neg, neg_sq, sub_neg_eq_add, zero_pow (by decide : 2 ≠ 0), add_zero]
  refine ⟨fun i => (hb i).1, fun i j hij => ⟨ha hij, ?_⟩⟩
  intro r hr
  have hL : 0 < r + 4 := by linarith only [hr.1]
  have hi : 0 < a i := by linarith only [(hb i).1]
  have hj := hi.trans (ha hij)
  have hlt : a i * a j < (r + 4)^2 := by
    rw [sq]
    exact (mul_lt_mul_of_pos_right (show a i < r + 4 by linarith only [hr.1, (hb i).2]) hj).trans
      (mul_lt_mul_of_pos_left (by linarith only [hr.1, (hb j).2]) hL)
  refine ⟨mul_lt_mul_of_pos_left (add_lt_add_right ((sq_lt_sq₀ hi.le hj.le).mpr (ha hij)) _) hL, ?_⟩
  linarith only [mul_pos (sub_pos.mpr (ha hij)) (sub_pos.mpr hlt)]

theorem box_nonempty (n : ℕ) : (box n).Nonempty := by
  obtain ⟨a, ha, hb, _⟩ := exists_seq_strictMono_tendsto' (by norm_num : (2 : ℝ) < 3)
  exact ⟨_, mem_box_of_ordered (a := fun i : Fin n => a i.val) (fun _ _ hij => ha hij)
    (fun i => hb i.val)⟩

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
