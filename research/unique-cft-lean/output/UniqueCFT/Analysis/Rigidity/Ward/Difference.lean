module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Module

/-! Shift differences on vector-valued sequences. An ordered product
of normalized differences preserves constants and removes whole
generalized eigenspaces of the shift, independently of their size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def shift : Module.End ℝ (ℕ → V) where
  toFun u n := u (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def difference (q : ℝ) : Module.End ℝ (ℕ → V) := shift - q • 1

theorem difference_apply (q : ℝ) (u : ℕ → V) (n : ℕ) :
    difference q u n = u (n+1) - q • u n := rfl

def Order (q : ℝ) (m : ℕ) (u : ℕ → V) : Prop := (difference q ^ m) u = 0

theorem difference_commute (q r : ℝ) :
    Commute (difference q : Module.End ℝ (ℕ → V)) (difference r) := by
  show difference q * difference r = difference r * difference q
  ext u n
  change difference q (difference r u) n = difference r (difference q u) n
  simp only [difference_apply]
  module

def average : List ℝ → Module.End ℝ (ℕ → V)
  | [] => 1
  | q :: l => average l * ((1-q)⁻¹ • difference q)

theorem average_nil (u : ℕ → V) : average [] u = u := rfl

theorem average_cons (q : ℝ) (l : List ℝ) (u : ℕ → V) :
    average (q::l) u = average l ((1-q)⁻¹ • difference q u) := rfl

theorem average_append (l k : List ℝ) (u : ℕ → V) :
    average (l++k) u = average k (average l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons q l ih => exact ih _

theorem average_difference (l : List ℝ) (q : ℝ) (u : ℕ → V) :
    average l (difference q u) = difference q (average l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons r l ih =>
    rw [average_cons,average_cons,← ih,map_smul]
    have h : difference r (difference q u) = difference q (difference r u) :=
      DFunLike.congr_fun (difference_commute r q).eq u
    rw [h,map_smul,map_smul]

theorem average_commute (l k : List ℝ) (u : ℕ → V) :
    average l (average k u) = average k (average l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons r l ih =>
    rw [average_cons,average_cons,← ih,← average_difference,map_smul,map_smul,map_smul]

variable {q : ℝ} {m : ℕ} {u v : ℕ → V} {l : List ℝ}

theorem Order.succ : Order q (m+1) u ↔ Order q m (difference q u) := by
  rw [Order,Order,pow_succ]
  rfl

theorem Order.zero : Order q 0 u ↔ u = 0 := by
  rw [Order,pow_zero]
  rfl

theorem Order.mono (h : Order q m u) {n : ℕ} (hm : m ≤ n) : Order q n u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold Order at *
  rw [add_comm,pow_add,mul_apply_eq_comp,h,map_zero]

theorem Order.sub (h : Order q m u) (k : Order q m v) : Order q m (u-v) :=
  (map_sub _ _ _).trans ((congrArg₂ (· - ·) h k).trans (sub_self _))

theorem Order.add (h : Order q m u) (k : Order q m v) : Order q m (u+v) :=
  (map_add _ _ _).trans ((congrArg₂ (· + ·) h k).trans (add_zero _))

theorem Order.smul (h : Order q m u) (a : ℝ) : Order q m (a • u) :=
  (map_smul _ _ _).trans ((congrArg (a • ·) h).trans (smul_zero _))

theorem Order.average (h : Order q m u) (l : List ℝ) : Order q m (Ward.average l u) := by
  induction m generalizing u with
  | zero => rw [Order.zero,Order.zero.mp h,map_zero]
  | succ m ih =>
    rw [Order.succ,← average_difference]
    exact ih (Order.succ.mp h)

theorem Order.removed (h : Order q m u) : Ward.average (List.replicate m q) u = 0 := by
  induction m generalizing u with
  | zero => exact Order.zero.mp h
  | succ m ih =>
    rw [List.replicate_succ,average_cons,map_smul,ih (Order.succ.mp h),smul_zero]

theorem Order.average_injective (h : Order 1 m u) (hl : 1 ∉ l)
    (he : Ward.average l u = 0) : u = 0 := by
  induction m generalizing u with
  | zero => exact Order.zero.mp h
  | succ m ih =>
    have hz : difference 1 u = 0 := ih (Order.succ.mp h)
      (by rw [average_difference,he,map_zero])
    suffices Ward.average l u = u from this.symm.trans he
    clear h he ih
    induction l with
    | nil => rfl
    | cons q l ih =>
      obtain ⟨hq,hl⟩ := not_or.mp (mt List.mem_cons.mpr hl)
      have hd : difference q u = (1-q) • u := by
        ext n
        have hn := congrFun hz n
        rw [difference_apply,one_smul,Pi.zero_apply,sub_eq_zero] at hn
        rw [difference_apply,hn,Pi.smul_apply,sub_smul,one_smul]
      rw [average_cons,hd,inv_smul_smul₀ (sub_ne_zero.mpr hq)]
      exact ih hl

end UniqueCFT.Rigidity.Ward
end
