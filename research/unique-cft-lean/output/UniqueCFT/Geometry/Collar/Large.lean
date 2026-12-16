module

public import UniqueCFT.Geometry.Collar.Across
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Large radial envelopes for two transverse wings. Their common
filled hull is strictly preserved by every inward dilation. The two
open wings stay separated even after taking closures. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Metric Bornology

def largeSide (t u : ℝ) (i : Bool) (z : ℂ) := if i then -across t u z else across t u z

def largeCap (r t u ξ : ℝ) (i : Bool) :=
  ball (0:ℂ) (20*r) ∩ {z | 2*ξ*‖z‖ - ξ*r < largeSide t u i z}

def large (r t u ξ : ℝ) (i : Bool) := largeCap r t u ξ i \ closedBall 0 r

def largeHull (r t u ξ : ℝ) :=
  ball (0:ℂ) r ∪ largeCap r t u ξ false ∪ largeCap r t u ξ true

variable {r t u ξ k ρ : ℝ} {z : ℂ} {i : Bool} {U V : Set ℂ}

theorem largeSide_continuous (t u : ℝ) (i : Bool) : Continuous (largeSide t u i) := by
  unfold largeSide
  cases i <;> simp only [across,Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem largeCap_open (r t u ξ : ℝ) (i : Bool) : IsOpen (largeCap r t u ξ i) :=
  isOpen_ball.inter (isOpen_lt (by fun_prop) (largeSide_continuous _ _ _))

theorem large_open (r t u ξ : ℝ) (i : Bool) : IsOpen (large r t u ξ i) :=
  (largeCap_open _ _ _ _ _).sdiff isClosed_closedBall

theorem large_bounded (r t u ξ : ℝ) (i : Bool) : IsBounded (large r t u ξ i) :=
  (isBounded_ball (x := (0:ℂ)) (r := 20*r)).subset (fun _ hz => hz.1.1)

theorem mem_large (r t u ξ : ℝ) (i : Bool) (z : ℂ) :
    z ∈ large r t u ξ i ↔ r < ‖z‖ ∧ ‖z‖ < 20*r ∧ 2*ξ*‖z‖ - ξ*r < largeSide t u i z := by
  simp only [large,largeCap,mem_sdiff,mem_inter_iff,mem_ofPred_eq,mem_ball,
    mem_closedBall,dist_zero_right,not_le]
  exact and_comm

theorem largeSide_margin (hξ : 0 < ξ) (hz : z ∈ large r t u ξ i) :
    ξ*r < largeSide t u i z := by
  obtain ⟨hl,_,ht⟩ := (mem_large _ _ _ _ _ _).mp hz
  linarith only [ht,mul_lt_mul_of_pos_left hl hξ]

theorem large_across (r t u : ℝ) (hξ : 0 < ξ) :
    AcrossDisk r t u (ξ*r/2) (large r t u ξ false) (large r t u ξ true) := by
  constructor
  · intro z hz
    obtain ⟨hl,hr,_⟩ := (mem_large _ _ _ _ _ _).mp hz
    have hh : ξ*r < across t u z := largeSide_margin hξ hz
    exact ⟨hl.le,hr.le,by linarith only [hh]⟩
  intro z hz
  obtain ⟨hl,hr,_⟩ := (mem_large _ _ _ _ _ _).mp hz
  have hh : ξ*r < -across t u z := largeSide_margin hξ hz
  exact ⟨hl.le,hr.le,by linarith only [hh]⟩

theorem large_disjoint (hr : 0 < r) (hξ : 0 < ξ) :
    Disjoint (closure (large r t u ξ false)) (closure (large r t u ξ true)) := by
  have hd (i : Bool) : closure (large r t u ξ i) ⊆ {z | ξ*r ≤ largeSide t u i z} :=
    closure_minimal (fun _ hz => (largeSide_margin hξ hz).le)
      (isClosed_le continuous_const (largeSide_continuous _ _ _))
  refine disjoint_left.mpr ?_
  intro z hz hw
  have hh : ξ*r ≤ across t u z := hd _ hz
  have hk : ξ*r ≤ -across t u z := hd _ hw
  linarith only [hh,hk,mul_pos hξ hr]

theorem large_base (r t u ξ : ℝ) (i : Bool) : Disjoint (ball 0 r) (large r t u ξ i) :=
  disjoint_left.mpr fun _ hz hw => hw.2 (ball_subset_closedBall hz)

private theorem large_include (hr : 0 < r) (_hp : 0 < ρ) (hξ : 0 < ξ)
    (hρ : 40*ξ*r ≤ ρ) (ho : IsOpen U) (i : Bool)
    (hh : ∀ z ∈ U, r ≤ ‖z‖ ∧ ‖z‖ ≤ 20*r ∧ 2*ρ ≤ largeSide t u i z) : U ⊆ large r t u ξ i := by
  have hi : U ⊆ closedBall 0 (20*r) := fun z hz =>
    mem_closedBall.mpr ((dist_zero_right z).trans_le (hh z hz).2.1)
  have hd : ball 0 r ⊆ Uᶜ := by
    intro z hz hu
    rw [mem_ball,dist_zero_right] at hz
    exact hz.not_ge (hh z hu).1
  have he := closure_minimal hd ho.isClosed_compl
  rw [closure_ball 0 hr.ne'] at he
  have hu := interior_maximal hi ho
  rw [interior_closedBall' (0:ℂ)] at hu
  intro z hz
  refine ⟨⟨hu hz,?_⟩,fun hn => he hn hz⟩
  change 2*ξ*‖z‖ - ξ*r < largeSide t u i z
  linarith only [hρ,(hh z hz).2.2,mul_pos hξ hr,mul_le_mul_of_nonneg_left (hh z hz).2.1 hξ.le]

theorem AcrossDisk.large_subset (h : AcrossDisk r t u ρ U V) (hr : 0 < r)
    (hp : 0 < ρ) (hU : IsOpen U) (hV : IsOpen V) (hξ : 0 < ξ) (hρ : 40*ξ*r ≤ ρ) :
    U ⊆ large r t u ξ false ∧ V ⊆ large r t u ξ true := by
  refine ⟨large_include hr hp hξ hρ hU false h.left,large_include hr hp hξ hρ hV true ?_⟩
  exact fun z hz => ⟨(h.right z hz).1,(h.right z hz).2.1,le_neg.mpr (h.right z hz).2.2⟩

end UniqueCFT.Geometry.Collar.Band
end
