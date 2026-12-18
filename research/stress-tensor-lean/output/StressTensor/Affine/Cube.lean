module

public import StressTensor.Affine.Move
public import StressTensor.Affine.Grid
public import StressTensor.Unit.Covariance
public import StressTensor.Contact.Charge

/-! The finite-lattice affine observable is equivariant for every signed
coordinate permutation. This is true after averaging priorities, for
every odd block size and for every truncation radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)
open UniqueCFT.Report.Response.Block (owner owner_mem owner_eq)
open UniqueCFT.Report.Seam (mem_cell)
open StressTensor.Contact (site_zero)

variable (a : Cube) (A : Tensor)

/-- Both signs in the rank-two polarization are carried by the response. -/
def rotate : Tensor := Matrix.of fun i j =>
  Cube.sign (a.reverse i) (Cube.sign (a.reverse j) (A (a.axis i) (a.axis j)))

theorem site_pow (s : ℕ) (x : Site) : a.site (s • x) = s • a.site x := by
  induction s with
  | zero => simp [site_zero]
  | succ n ih =>
    have ha (y z : Site) : a.site (y + z) = a.site y + a.site z := a.act_add y z
    rw [succ_nsmul, succ_nsmul, ha, ih]

theorem velocity_cube (x : Site) :
    velocity (rotate a A) 0 (a.site x) = a.act (velocity A 0 x) := by
  funext i
  simp only [velocity, sub_zero, ← a.site_point]
  change (∑ j, rotate a A i j * a.act (latticePoint 1 x) j) =
    Cube.sign (a.reverse i) (∑ j, A (a.axis i) j * latticePoint 1 x j)
  rw [← Equiv.sum_comp a.axis (fun j => A (a.axis i) j * latticePoint 1 x j)]
  cases h : a.reverse i
  · simp only [Cube.sign, Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases h' : a.reverse j <;> simp [rotate, Cube.act, Cube.sign, h, h']
  simp only [Cube.sign, ↓reduceIte, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h' : a.reverse j <;> simp [rotate, Cube.act, Cube.sign, h, h']

theorem spin_difference_cube (σ : SpinConfiguration) (x : Site) (i : Fin 3) :
    Ward.spinDifference 1 (a.axis i) (σ ∘ a.site) x =
      Cube.sign (a.reverse i) (Ward.spinDifference 1 i σ (a.site x)) := by
  have hp (y z : Site) : a.site (y + z) = a.site y + a.site z := a.act_add y z
  have hm (y z : Site) : a.site (y - z) = a.site y - a.site z := a.act_sub y z
  have he : a.site (Pi.single (a.axis i) 1) = Cube.sign (a.reverse i) (Pi.single i 1) := by
    change a.act _ = _
    rw [Cube.unit_axis, Equiv.symm_apply_apply]
  cases hr : a.reverse i <;>
    simp only [Ward.spinDifference, spinValue, Function.comp_apply, hp, hm, he, hr, Cube.sign,
      Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

theorem change_cube (σ : SpinConfiguration) (x : Site) :
    change (velocity A 0) 0 (σ ∘ a.site) x = change (velocity (rotate a A) 0) 0 σ (a.site x) := by
  simp only [change, Pi.zero_apply, zero_mul, add_zero, velocity_cube]
  rw [← Equiv.sum_comp a.axis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spin_difference_cube, Cube.act]
  cases hr : a.reverse i <;> simp [Cube.sign]

variable (ν : CriticalState) (s : ℕ) (M : ℝ)

def siteEquiv : Equiv.Perm ↥(domain s M) :=
  Equiv.subtypeEquiv a.site fun i => (a.mem_box _ i).symm

theorem cube_covariance :
    Covariance ν (domain s M) (domain s M) (strength ν s) (strength ν s)
      (velocity A 0) (velocity (rotate a A) 0) 0 0 (fun σ => σ ∘ a.site)
      (reindex (siteEquiv a s M)) where
  spin h := a.spin ν h
  sig σ := rfl
  dir σ := by
    ext i
    exact congrArg (strength ν s i.val * ·) (change_cube a A σ i.val)

variable {s} (hs : Odd s)

include hs

theorem owner_cube (i : Site) : owner s (a.site i) = a.site (owner s i) := by
  apply owner_eq hs.pos
  have hx : i - s • owner s i ∈ UniqueCFT.Report.Seam.cell s 0 := by
    simpa only [mem_cell, smul_zero, sub_zero] using owner_mem hs.pos i
  have hy := (a.cell hs (i - s • owner s i)).mpr hx
  have hd (x y : Site) : a.site (x - y) = a.site x - a.site y := a.act_sub x y
  simpa only [mem_cell, smul_zero, sub_zero, hd, site_pow] using hy

theorem centers_cube (i : Site) :
    i ∈ centers (domain s M) s 0 ↔ a.site i ∈ centers (domain s M) s 0 := by
  simp only [centers, sub_zero, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact Or.inl (site_zero a)
    exact Or.inr ⟨a.site x, (a.mem_box _ _).mpr hx, owner_cube a hs x⟩
  rintro (he | ⟨x, hx, hy⟩)
  · exact Or.inl (a.site.injective (he.trans (site_zero a).symm))
  obtain ⟨y, rfl⟩ := a.site.surjective x
  exact Or.inr ⟨y, (a.mem_box _ _).mp hx,
    a.site.injective ((owner_cube a hs y).symm.trans hy)⟩

def gridEquiv (a : Cube) {s : ℕ} (hs : Odd s) (M : ℝ) :
    Equiv.Perm (Label (domain s M) s 0) :=
  Equiv.subtypeEquiv a.site (centers_cube a M hs)

theorem label_cube (i : ↥(domain s M)) :
    gridEquiv a hs M (label (domain s M) s 0 i) =
      label (domain s M) s 0 (siteEquiv a s M i) := by
  apply Subtype.ext
  change a.site (owner s (i.val - 0)) = owner s (a.site i.val - 0)
  rw [sub_zero, sub_zero, owner_cube a hs]

theorem visible_cube (S : Finset (Label (domain s M) s 0)) (x : Space (domain s M)) :
    select (visible (domain s M) (label (domain s M) s 0) S) (reindex (siteEquiv a s M) x) 0 =
      reindex (siteEquiv a s M) (select
        (visible (domain s M) (label (domain s M) s 0) (S.map (gridEquiv a hs M).toEmbedding)) x 0) := by
  apply select_reindex
  intro i
  simp only [visible, Finset.mem_filter, Finset.mem_univ, true_and, ← label_cube a M hs]
  simp

theorem fixed_cube (σ : SpinConfiguration) :
    fixed ν s M A (σ ∘ a.site) = fixed ν s M (rotate a A) σ := by
  have h := (cube_covariance a A ν s M).centered (label (domain s M) s 0)
    (label (domain s M) s 0) (gridEquiv a hs M) (visible_cube a M hs)
    (origin (domain s M) s 0) σ
  have ho : gridEquiv a hs M (origin (domain s M) s 0) = origin (domain s M) s 0 :=
    Subtype.ext (site_zero a)
  rw [ho] at h
  exact congrArg (((s : ℝ) ^ (-3 : ℝ)) * ·) h

omit hs

theorem fixed_even (s : ℕ) (σ : SpinConfiguration) :
    fixed ν s M A (fun x => !(σ x)) = fixed ν s M A σ :=
  congrArg (((s : ℝ) ^ (-3 : ℝ)) * ·)
    (cell_flip ν (strength ν s) (velocity A 0) 0 (label (domain s M) s 0)
      (origin (domain s M) s 0) σ)

theorem profile_covariant (l ω : ℝ) : Unit.Cell.Covariant (profile ν l ω) where
  add A B S := fixed_add _ _ _ _ _
  smul c A S := fixed_smul _ _ _ _ _
  perm a ha A S σ := by
    have h : rotate a A = Matrix.of (fun i j => A (a.axis i) (a.axis j)) := by
      ext i j
      simp [rotate, ha, Cube.sign]
    rw [← h]
    exact fixed_cube a A ν (cutoff l ω S) (side_odd l S) σ

end StressTensor.Affine
end
