module

public import UniqueCFT.Analysis.Rigidity.Profile.Smooth
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local large-mesh estimates suffice. The finitely many exceptional
meshes use only finitely many table values on a bounded patch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter Metric Set
open scoped Topology

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] {b : ℕ}
    {x : Point ι} {r a : ℝ} {g : Data ι V}

theorem row_bound (g : Data ι V) (x : Point ι) (r : ℝ) (b n m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ball x r, ∀ y, Band m (cell b n z) y → ‖g n y‖ ≤ C := by
  let k := (⌈(b:ℝ)^n*r⌉₊ + 1 : ℕ)
  let u := cell b n x
  let S (i : ι) := Icc (u i - k - m) (u i + k + m)
  have hs : {y : Grid ι | ∀ i, y i ∈ S i}.Finite :=
    Set.Finite.pi' fun _ => finite_Icc _ _
  obtain ⟨C,hC⟩ := (hs.image (fun y => ‖g n y‖)).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun z hz y hy => le_trans (hC ?_) (le_max_left _ _)⟩
  refine ⟨y,?_,rfl⟩
  intro i
  have hh : ⌈(b:ℝ)^n * dist x z⌉₊+1 ≤ k :=
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_left
      ((dist_comm _ _).trans_le (mem_ball.mp hz).le) (by positivity))) _
  obtain ⟨h₁,h₂⟩ := cell_band b n x z i
  obtain ⟨h₃,h₄⟩ := hy i
  unfold S u
  constructor <;> omega

theorem local_initial (hb : 2 ≤ b) (x : Point ι) (r : ℝ) (g : Data ι V) :
    Initial (localMesh hb x r) (fun _ => g) := by
  intro m
  obtain ⟨C,hc,h⟩ := row_bound g x r b 0 m
  exact ⟨C,hc,fun z => h _ z.property⟩

/-- An estimate in physical coordinates, required only eventually in n. -/
def Estimate (b : ℕ) (g : Data ι V) (x : Point ι) (r a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y : Grid ι,
    dist (site b n y) x < r → ‖g n y‖ ≤ C*a^n

theorem Estimate.decay (h : Estimate b g x r a) (hb : 2 ≤ b) (hr : 0 < r) (ha : 0 < a) :
    Decay (localMesh hb x (r/2)) a (fun _ => g) := by
  intro m
  obtain ⟨K,hK,hg⟩ := h
  have ht := (mesh_zero hb).const_mul ((m:ℝ)+1)
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg.and (ht.eventually_lt_const (half_pos hr)))
  choose c hc hu using fun n => row_bound g x (r/2) b n m
  let D := ∑ n ∈ Finset.range N, c n / a^n
  have hd : 0 ≤ D := Finset.sum_nonneg fun n _ => div_nonneg (hc n) (pow_nonneg ha.le n)
  refine ⟨max K D,le_max_of_le_left hK,?_⟩
  intro z n y hy
  change Band m (cell b n z.val) y at hy
  change ‖g n y‖ ≤ _
  rcases le_or_gt N n with hn | hn
  · obtain ⟨hf,hw⟩ := hN n hn
    rw [←div_eq_mul_inv] at hw
    have hx := (dist_triangle _ z.val x).trans_lt
      ((add_lt_add ((hy.site_dist hb).trans_lt hw) (mem_ball.mp z.property)).trans_eq
        (add_halves r))
    exact (hf y hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ha.le n))
  apply (hu n _ z.property y hy).trans
  apply (div_le_iff₀ (pow_pos ha n)).mp
  apply le_trans _ (le_max_right K D)
  exact Finset.single_le_sum (f := fun k => c k / a^k)
    (fun k _ => div_nonneg (hc k) (pow_nonneg ha.le k)) (Finset.mem_range.mpr hn)

variable [DecidableEq ι] [NormedSpace ℝ V] [CompleteSpace V] {U : Set (Point ι)}

def error (b : ℕ) (g : Data ι V) : Data ι V := fun n z => g (n+1) (b • z) - g n z

def mixed (l : List ι) (g : Data ι V) : Data ι V := fun n => diff l (g n)

theorem regular_of_estimate (hb : 2 ≤ b)
    (hh : ∀ x ∈ U, ∀ q : ℕ, ∃ r : ℝ, 0 < r ∧
      Estimate b (error b g) x r (rate b q) ∧
      ∃ p : ℕ, ∀ i, Estimate b (mixed (List.replicate p i) g) x r (rate b q)) :
    Regular b g U := by
  apply regular_of_tables hb
  intro x hx q
  obtain ⟨r,hr,he,p,hp⟩ := hh x hx q
  have ha : 0 < rate b q := by have := base_pos hb; unfold rate; positivity
  exact ⟨r/2,half_pos hr,local_initial hb x _ g,he.decay hb hr ha,
    p,fun i => (hp i).decay hb hr ha⟩

end UniqueCFT.Rigidity.Profile
end
