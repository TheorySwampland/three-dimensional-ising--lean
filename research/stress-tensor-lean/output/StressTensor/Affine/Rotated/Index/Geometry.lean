module

public import StressTensor.Affine.Rotated.Index.Bad
public import StressTensor.Affine.Rotated.Panel
public import StressTensor.Affine.Edge.Exchange

/-! A common fine partition for the rotated row mask and an axial
column mask. Only the visibility may jump across an oblique face. The
detector strength remains constant on all fine blocks. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open Filter QFTInfra.Foundation QFTModel.Ising3D Exchange Translation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open StressTensor.Local.Grid (mesh)

variable {D : Finset Site} {a : Site} {s l : ℕ} {M : ℝ}

theorem Frame.index_offset (f : Frame s) (i x : Site) :
    f.index (i-x) = owner f.U (latticePoint (mesh s) x) (latticePoint (mesh s) i) := by
  have h : latticePoint (mesh s) (i-x) = latticePoint (mesh s) i - latticePoint (mesh s) x := by
    ext d
    simp [latticePoint, mul_sub]
  unfold Frame.index owner coord
  rw [h, sub_zero]

theorem mask_geometry (ν : CriticalState) :
    ∀ᶠ s : ℕ in atTop, ∀ {M : ℝ} {D : Finset Site} {a : Site} {l : ℕ},
      1 ≤ M → M ≤ (s:ℝ)^exponent → s ≤ l → (l:ℝ) ≤ M*s →
      Edge.Region D a l → (∀ i ∈ D, (latticeRadius i:ℝ) ≤ M*s) →
      ∀ (f : Frame s) (x y : Site) (P : Finset (f.Label D x))
        (Q : Finset (Affine.Label D s y)) (e : Fin 3),
        Geometry ν 27 3 s (16*M) D 0 (strength ν s)
          (visible D (f.label D x) P ∩ visible D (Affine.label D s y) Q) e := by
  filter_upwards [Edge.width_eventually] with s h
  obtain ⟨hs,w,hw,hu,hv,hw'⟩ := h
  intro M D a l hm hM hsl hl hD hr f x y P Q e
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hm' : M ≤ 16*M := by linarith only [hm]
  have hwm := mul_le_mul_of_nonneg_right hm' hs'.le
  have hwl : w ≤ l := by omega
  let π := Edge.cut D a hw hwl
  obtain ⟨A, hA, ha⟩ := rotated_bad f.orthogonal hD (latticePoint (mesh s) x) hs hm hl hw hu
  let B := Edge.bad D a l s y w
  have hB := Edge.card_bad_real hD hs' (by linarith : (s:ℝ) ≤ 3*s) hm hl hw hw' y
  have hsig := Edge.strength_sq ν hs le_rfl (by omega : s ≤ 3*s)
  refine ⟨fun i hi => by rw [sub_zero]; exact (hr i hi).trans hwm, ?_, hsig,
    Edge.Index l w, inferInstance, inferInstance, π, ∅, A ∪ B,
    Edge.card_power hs hm hM hl hv, ?_, ?_, ?_, fun _ _ _ _ => rfl, ?_, ?_⟩
  · rw [hD.card, Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hl.trans hwm) 3
  · exact Edge.cut_partition hD hw hwl (by omega : 2*w ≤ s)
      (Edge.constant_grid D s x _) (by exact_mod_cast hs)
      (by exact_mod_cast (show 2*w ≤ s by omega)) (by positivity) hv
      (by norm_num) (fun i _ => hsig i) e
  · intro i j he
    have hi : (latticeRadius (i.val-j.val):ℝ) < 2*w := by
      exact_mod_cast Edge.cut_resolution hD hw hwl i j he
    linarith only [hi, hw']
  · rw [Finset.card_empty, Nat.cast_zero]
    positivity
  · have hh : ((A ∪ B).card:ℝ) ≤ (A.card:ℝ) + B.card := by
      exact_mod_cast Finset.card_union_le A B
    have h₁ : (A.card:ℝ) ≤ 1024 * (s:ℝ)^(-exponent) * M^3 * (s:ℝ)^3 := by
      refine hA.trans ?_
      calc
        _ ≤ 1024 * ((s:ℝ)^(-exponent)*s) * M^3 * (s:ℝ)^2 := by gcongr
        _ = _ := by ring
    have h₂ : (B.card:ℝ) ≤ 90 * (s:ℝ)^(-exponent) * M^3 * (s:ℝ)^3 := hB
    have hp : 0 ≤ (s:ℝ)^(-exponent) * M^3 * (s:ℝ)^3 := by positivity
    linarith only [hh, h₁, h₂, hp]
  intro i j he hg
  simp only [Finset.mem_union, not_or] at hg
  have h₁ : f.label D x i = f.label D x j := by
    apply Subtype.ext
    change f.index (i.val-x) = f.index (j.val-x)
    rw [f.index_offset, f.index_offset]
    exact ha i j (Edge.cut_resolution hD hw hwl i j he) hg.1
  have h₂ : Affine.label D s y i = Affine.label D s y j :=
    Subtype.ext (Edge.good_owner hD hw hwl hs he hg.2)
  simp only [Amplified.mask_apply, Finset.mem_inter, visible, Finset.mem_filter,
    Finset.mem_univ, h₁, h₂, strength]

theorem geometry_grid (ν : CriticalState) :
    ∀ᶠ s : ℕ in atTop, ∀ R : ℝ, 64*(s:ℝ) ≤ R → R/s ≤ (s:ℝ)^exponent →
      ∀ (f : Frame s) (x y : Site) (P : Finset (f.Label (outerBox R) x))
        (Q : Finset (Affine.Label (outerBox R) s y)) (e : Fin 3),
        Geometry ν 27 3 s (16*(R/s)) (outerBox R) 0 (strength ν s)
          (visible (outerBox R) (f.label (outerBox R) x) P ∩
            visible (outerBox R) (Affine.label (outerBox R) s y) Q) e := by
  filter_upwards [mask_geometry ν, eventually_ge_atTop 1] with s h hs
  intro R hR hM f x y P Q e
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs'
  have hl := Nat.lt_floor_add_one (R/4)
  have hu := Nat.floor_le (by linarith : 0 ≤ R/4)
  have hm : 1 ≤ R/s := (le_div_iff₀ hs₀).mpr (by linarith)
  have he : R/s*s = R := div_mul_cancel₀ _ hs₀.ne'
  refine h hm hM ?_ ?_ (Edge.region_box ⌊R/4⌋₊) ?_ f x y P Q e
  · exact_mod_cast (show (s:ℝ) ≤ 2*⌊R/4⌋₊+1 by linarith)
  · rw [he]
    push_cast
    linarith
  intro i hi
  rw [he]
  have hi' : (latticeRadius i:ℝ) ≤ ⌊R/4⌋₊ := by
    exact_mod_cast mem_box_iff_latticeRadius_le.mp hi
  linarith

end StressTensor.Affine.Rotated
end
