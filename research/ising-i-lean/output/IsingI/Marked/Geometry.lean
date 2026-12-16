module

public import IsingI.Marked
public import IsingI.Marked.Leg
import IsingI.WireBound.Geometry
import NonGaussianQFT.Grid.Limit
import NonGaussianQFT.Energy.Covariance

/-! The two choices of domain for the reflected wiring estimate.
Keep the precise induced graph when the buffer is intact. Otherwise fill
the two buffers and use the critical correlation at the reflected distance. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Grid Lattice

variable {n r b s L : ℕ} {i : Fin 3} {x : Site}

private theorem reflected_distance (i : Fin 3) (x : Site) :
    2 * (x i).natAbs ≤ latticeRadius (reflectSite i x - x) := by
  refine le_trans ?_ (Finset.le_sup (f := fun j => ((reflectSite i x - x) j).natAbs)
    (Finset.mem_univ i))
  simp only [Pi.sub_apply, reflectSite_apply, Function.update_self]
  omega

/-- The separation of the reflected centers covers the two disjoint buffers. -/
theorem buffer_separation (hL : 4 * b + 1 ≤ L) (hsl : L * r ≤ s)
    (hx : (s : ℤ) ≤ 4 * x i) :
    2 * (b * r) ≤ latticeRadius (reflectSite i x - x) := by
  have hl := (Nat.mul_le_mul_right r hL).trans hsl
  rw [add_mul, one_mul, mul_assoc] at hl
  exact le_trans (by omega) (reflected_distance i x)

/-- At distance at least half of s the critical correlation is at most
216 times the ball average in the prescribed density convention. -/
theorem reflected_corr_bound (ν : CriticalState) (T : Finset Site) (hs : 0 < s)
    (hx : (s : ℤ) ≤ 4 * x i) :
    G T x (reflectSite i x) ≤ 216 * density ν s := by
  let t := (s + 1) / 2
  have ht : 0 < t := by unfold t; omega
  have hts : t ≤ s := by unfold t; omega
  have hdist : t ≤ latticeRadius (reflectSite i x - x) :=
    le_trans (by unfold t; omega) (reflected_distance i x)
  have hsub : box t ⊆ box s := fun _ hy =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hy).trans hts)
  have hχ : boxSusceptibility ν t ≤ boxSusceptibility ν s :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => ν.spinCorrelation_nonneg y
  have hst : (s : ℝ) ≤ 2 * (t : ℝ) := by
    exact_mod_cast (show s ≤ 2 * t by unfold t; omega)
  refine (G_le_spinCorrelation ν T x _).trans ((ν.selectionMMS.upper _).trans
    ((ν.selectionMMS.antitone hdist).trans ?_))
  rw [density, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ (2 * (t : ℝ))^3 * axialCorrelation ν t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hst _)
        (ν.spinCorrelation_nonneg _)
    _ = 8 * ((t : ℝ)^3 * axialCorrelation ν t) := by ring
    _ ≤ 8 * (27 * boxSusceptibility ν t) :=
      mul_le_mul_of_nonneg_left (ν.selectionMMS.axial_cube_le t ht) (by norm_num)
    _ ≤ _ := by linarith only [hχ]

/-- Intrinsic lattice domain left after disclosing the positive-side
components and their reflections. -/
def residual (n : ℕ) (i : Fin 3) (H : Finset ↥(box n)) : Finset Site :=
  ((foldedBox n i).both H H).map (Function.Embedding.subtype _)

private theorem mem_residual (H : Finset ↥(box n)) (y : ↥(box n)) :
    y.val ∈ residual n i H ↔ y ∈ (foldedBox n i).both H H :=
  Finset.mem_map' _ (a := y)

private theorem residual_subset (H : Finset ↥(box n)) :
    residual n i H ⊆ box n := by
  intro z hz
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hz
  exact a.property

theorem residual_corr (H : Finset ↥(box n)) (hx : x ∈ box n) :
    G (residual n i H) x (reflectSite i x) =
      (graph (box n)).corrIn ((foldedBox n i).both H H) ⟨x, hx⟩
        ((foldedBox n i).flip ⟨x, hx⟩) := by
  have h : inside (box n) (residual n i H) = (foldedBox n i).both H H := by
    ext z
    exact mem_inside.trans (mem_residual H z)
  rw [← h, corrIn_inside (residual_subset H)]
  rfl

theorem residual_buffers {H : Finset ↥(box n)} (hbox : translate x (box r) ⊆ box n)
    (hwin : window n x r ⊆ H) :
    translate x (box r) ⊆ residual n i H ∧
      translate (reflectSite i x) (box r) ⊆ residual n i H := by
  constructor
  · intro z hz
    exact (mem_residual H ⟨z, hbox hz⟩).mpr
      ((foldedBox n i).mem_both.mpr (.inl (.inl (hwin (mem_inside.mpr hz)))))
  · intro z hz
    have ha : reflectSite i z ∈ translate x (box r) := by
      have h := (reflectSite_mem_box_iff i r _).mpr (mem_translate.mp hz)
      rw [reflectSite_sub, reflectSite_invol] at h
      exact mem_translate.mpr h
    have hzn := (reflectSite_mem_box_iff i n z).mp (hbox ha)
    exact (mem_residual H ⟨z, hzn⟩).mpr
      ((foldedBox n i).mem_both.mpr (.inr (hwin (mem_inside.mpr ha))))

variable {ν : CriticalState} {g : ℝ → WireBound.Pairing} {C : ℝ}

private theorem small_window (hr : 0 < r) (hb : 1 ≤ b) (hL : 4 * b + 1 ≤ L)
    (hsl : L * r ≤ s) (hx : (s : ℤ) ≤ 4 * x i) (n : ℕ) :
    window n x r ⊆ (foldedBox n i).side := by
  simpa only [one_mul] using window_subset_side (b := 1) hr (by omega) hsl hx n

/-- The intact-buffer comparison uses the exact same residual correlation.
For damaged buffers the restored larger graph is used only for an upper bound. -/
theorem foldBounds_of_doubleLeg (h : FoldHitComparison g)
    (hr : 0 < r) (hb : 1 ≤ b) (hL : 4 * b + 1 ≤ L) (hC : 0 ≤ C)
    (hd : ∀ t : ℝ, 0 ≤ t → WireBound.DoubleLeg ν (g t) r b C) :
    GoodFold ν r b L C ∧ RoughFold ν r L (216 * C) := by
  have hrad : r ≤ b * r := Nat.le_mul_of_pos_left _ hb
  constructor
  · intro s _ hsl i x hx n hxn hbox H hH hwin
    obtain ⟨h₁, h₂⟩ := residual_buffers (i := i) hbox hwin
    rw [← residual_corr]
    refine h n i hH (small_window hr hb hL hsl hx n) x r rfl
      (fun z hz => (mem_residual H z).mpr hz) ((WireBound.cube_mono x hrad).trans h₁)
      ((WireBound.cube_mono _ hrad).trans h₂) ((WireBound.cube_mono x hrad).trans hbox) ?_
    exact fun t ht => hd t ht _ _ _ h₁ h₂ (buffer_separation hL hsl hx)
  · intro s hs hsl i x hx n _ hbox H hH
    let T := box n ∪ translate x (box (b * r)) ∪ translate (reflectSite i x) (box (b * r))
    have h₁ : translate x (box (b * r)) ⊆ T :=
      Finset.subset_union_right.trans Finset.subset_union_left
    have h₂ : translate (reflectSite i x) (box (b * r)) ⊆ T := Finset.subset_union_right
    refine h n i hH (small_window hr hb hL hsl hx n) x r rfl (T := T)
      (fun z _ => Finset.mem_union_left _ (Finset.mem_union_left _ z.property))
      ((WireBound.cube_mono x hrad).trans h₁) ((WireBound.cube_mono _ hrad).trans h₂) hbox ?_
    intro t ht
    exact (hd t ht _ _ _ h₁ h₂ (buffer_separation hL hsl hx)).trans
      ((mul_le_mul_of_nonneg_left (reflected_corr_bound ν T hs hx)
        (div_nonneg hC (density_pos ν hr).le)).trans_eq (by ring))

end IsingI.BoxHit
end
