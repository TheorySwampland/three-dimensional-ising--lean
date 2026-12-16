module

public import UniqueCFT.Analysis.Rigidity.Profile.RadialParent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A positive separation weight with constants uniform in the
order of the neighboring cell and the scale of the parent cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι : Type*} [Fintype ι] {b n : ℕ} {x y : Grid ι} {δ : Gap ι} {c : ℝ}

def gapWeight (δ : Gap ι) (c : ℝ) (z : Grid ι) :=
  1 + 2*c + δ.val (realPoint z)

variable (hs : Stable δ c) (hn : ∀ x, 0 ≤ δ.val x)
include hs hn

theorem gap_one (z : Grid ι) : 1 ≤ gapWeight δ c z := by
  unfold gapWeight
  linarith only [hs.1,hn (realPoint z)]

theorem gap_near (h : dist (realPoint x) (realPoint y) ≤ n) :
    gapWeight δ c x ≤ (1+(n:ℝ))*gapWeight δ c y := by
  have hp : c ≤ gapWeight δ c y := by
    unfold gapWeight
    linarith only [hs.1,hn (realPoint y)]
  have hm := (hs.2 (realPoint x) (realPoint y)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hs.1))
  calc
    _ ≤ gapWeight δ c y + c*n := by unfold gapWeight; linarith only [hm]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) n)]

theorem gap_block (h : Block n x y) :
    gapWeight δ c x ≤ (1+(n:ℝ))*gapWeight δ c y ∧
    gapWeight δ c y ≤ (1+(n:ℝ))*gapWeight δ c x :=
  ⟨gap_near hs hn (by rw [dist_comm]; exact h.distance),gap_near hs hn h.distance⟩

theorem gap_parent_bounds (hb : 2 ≤ b) (y : Grid ι) :
    1 ≤ gapWeight δ c y ∧ gapWeight δ c y ≤ (b:ℝ)*gapWeight δ c (parent b y) := by
  refine ⟨gap_one hs hn y,?_⟩
  have hd := (parent_cell hb y).distance
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one] at hd
  have hm := (hs.2 (realPoint y) (realPoint (b • parent b y))).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hs.1))
  rw [realPoint_smul,δ.scale _ (base_pos hb)] at hm
  have h₁ := (base_one hb).le
  unfold gapWeight
  linarith only [hm,h₁,mul_le_mul_of_nonneg_right h₁ hs.1]

theorem gap_parent (hb : 2 ≤ b) (y : Grid ι) :
    gapWeight δ c y ≤ (b:ℝ)*gapWeight δ c (parent b y) :=
  (gap_parent_bounds hs hn hb y).2

variable [DecidableEq ι] {V : Type*} [NormedAddCommGroup V]

omit hs hn in
def SeparatedHigh (δ : Gap ι) (f : Grid ι → V) : Prop :=
  ∃ Q : ℕ, ∀ d : ℕ, ∀ i : ι, ∃ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ z,
    (1+δ.val (realPoint z))^d * ‖diff (List.replicate N i) f z‖ ≤ K * extent z^Q

omit hs hn in
def PolynomialBound (f : Grid ι → V) : Prop :=
  ∃ Q : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖f z‖ ≤ K * extent z^Q

omit [DecidableEq ι] in
theorem gap_compare (z : Grid ι) :
    gapWeight δ c z ≤ (1+2*c)*(1+δ.val (realPoint z)) := by
  unfold gapWeight
  linarith only [mul_nonneg hs.1 (hn (realPoint z))]

end UniqueCFT.Rigidity.Profile
end
