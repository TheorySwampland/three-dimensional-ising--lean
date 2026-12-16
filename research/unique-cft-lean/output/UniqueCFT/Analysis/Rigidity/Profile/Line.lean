module

public import UniqueCFT.Analysis.Rigidity.Profile.Mesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform estimate for the first discrete differences in a
neighborhood passes to the limit as a Lipschitz estimate. The
approximating table need not be continuous between nodes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter Metric
open scoped Topology

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    {u v : Grid ι} {m b n : ℕ} {C r : ℝ} {x y : Point ι}

theorem Band.variation {f : Grid ι → V} (h : Band m u v) (hc : 0 ≤ C)
    (hf : ∀ i z, Band m u z → ‖f (z+step i)-f z‖ ≤ C) :
    ‖f v-f u‖ ≤ 2*(Fintype.card ι:ℝ)*(m*C) := by
  let w : Grid ι := fun i => min (u i) (v i)
  have ha : Block m w u := by
    intro i
    obtain ⟨hl,hu⟩ := h i
    unfold w
    constructor <;> omega
  have hb : Block m w v := by
    intro i
    obtain ⟨hl,hu⟩ := h i
    unfold w
    constructor <;> omega
  have hd (i : ι) (z : Grid ι) (hz : Block m w z) : ‖f (z+step i)-f z‖ ≤ C := by
    apply hf
    intro j
    obtain ⟨hl,hu⟩ := h j
    obtain ⟨ha,hb⟩ := hz j
    unfold w at ha hb
    constructor <;> omega
  have h₁ := hb.bound hc hd
  have h₂ := ha.bound hc hd
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f w) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

abbrev Data (ι V : Type*) := ℕ → Grid ι → V

def read (b : ℕ) (g : Data ι V) (n : ℕ) (x : Point ι) := g n (cell b n x)

variable [NormedSpace ℝ V] {g : Data ι V} {f : Point ι → V}

def slope (b : ℕ) (g : Data ι V) (i : ι) : Data ι V :=
  fun n z => (b:ℝ)^n • (g n (z+step i) - g n z)

theorem line (hb : 2 ≤ b) (hc : 0 ≤ C)
    (hf : ∀ z : Point ι, dist z x < r → ∀ i, ‖read b (slope b g i) n z‖ ≤ C)
    (hy : dist y x + 3*((b:ℝ)^n)⁻¹ < r) :
    ‖read b g n y - read b g n x‖ ≤
      2*(Fintype.card ι:ℝ)*C * (dist y x + 2*((b:ℝ)^n)⁻¹) := by
  let m := ⌈(b:ℝ)^n*dist x y⌉₊ + 1
  have hp := pow_pos (base_pos hb) n
  have hu : (m : ℝ)/(b:ℝ)^n ≤ dist y x + 2*((b:ℝ)^n)⁻¹ := by
    rw [dist_comm y x,←div_eq_mul_inv,←mul_div_cancel_left₀ (dist x y) hp.ne',←add_div,
      div_le_div_iff_of_pos_right hp]
    simp only [m,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (mul_nonneg hp.le (dist_nonneg (x := x) (y := y)))]
  have hh (i : ι) (z : Grid ι) (hz : Band m (cell b n x) z) :
      ‖g n (z+step i)-g n z‖ ≤ C/(b:ℝ)^n := by
    have hm : dist (site b n z) x < r := by
      apply (hz.site_dist hb).trans_lt
      rw [add_div,one_div]
      linarith only [hu,hy]
    have h₀ := hf _ hm i
    rw [read,cell_site hb,slope,norm_smul_of_nonneg hp.le] at h₀
    exact (le_div_iff₀' hp).mpr h₀
  apply ((cell_band b n x y).variation (by positivity : 0 ≤ C/(b:ℝ)^n) hh).trans
  exact le_trans (le_of_eq (show 2*(Fintype.card ι:ℝ)*(m*(C/(b:ℝ)^n)) =
    2*(Fintype.card ι:ℝ)*C*((m:ℝ)/(b:ℝ)^n) by ring))
      (mul_le_mul_of_nonneg_left hu (by positivity))

theorem local_line (hb : 2 ≤ b) (hc : 0 ≤ C)
    (hf : ∀ᶠ z in 𝓝 x, Tendsto (fun n => read b g n z) atTop (𝓝 (f z)))
    (hd : ∀ᶠ z in atTop ×ˢ 𝓝 x, ∀ i, ‖read b (slope b g i) z.1 z.2‖ ≤ C) :
    ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ 2*(Fintype.card ι:ℝ)*C*dist y x := by
  obtain ⟨p,hp,r,hr,h⟩ := eventually_prod_nhds_iff.mp hd
  filter_upwards [hf,ball_mem_nhds x hr] with y hy hy'
  have hx := hf.self_of_nhds
  have hz (c : ℝ) : Tendsto (fun n : ℕ => dist y x + c*((b:ℝ)^n)⁻¹)
      atTop (𝓝 (dist y x)) := by
    simpa only [mul_zero,add_zero] using ((mesh_zero hb).const_mul c).const_add (dist y x)
  apply le_of_tendsto_of_tendsto ((hy.sub hx).norm) ((hz 2).const_mul _)
  filter_upwards [hp,(hz 3).eventually_lt_const (mem_ball.mp hy')] with n hn hn'
  exact line hb hc (fun _ ht => h hn ht) hn'

end UniqueCFT.Rigidity.Profile
end
