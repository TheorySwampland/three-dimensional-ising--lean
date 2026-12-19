module

public import StressTensor.IsingIII.Score.Sparse.Layout
public import UniqueCFT.Lattice.Report.Spatial.Cube

/-! Translating the anchor or applying a signed permutation relabels each
group internally. Reflections can swap the two neighbors used to define a
balanced spin, which leaves the balance criterion unchanged. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open QFTModel.Ising3D
open UniqueCFT.Report.Spatial (Cube)

private theorem site_add (a : Cube) (x y : Site) :
    a.site (x + y) = a.site x + a.site y := a.act_add _ _

private theorem site_sub (a : Cube) (x y : Site) :
    a.site (x - y) = a.site x - a.site y := a.act_sub _ _

private theorem site_single (a : Cube) (d : Fin 3) (r : ℤ) :
    a.site (Pi.single d r) =
      Pi.single (a.axis.symm d) (Cube.sign (a.reverse (a.axis.symm d)) r) := by
  funext i
  by_cases h : i = a.axis.symm d
  · subst i
    simp [Cube.site_apply]
  have hn : a.axis i ≠ d := fun he => h (a.axis.eq_symm_apply.mpr he)
  simp [Cube.site_apply, hn, h, Cube.sign]

private theorem sign_offset {k : ℕ} (j : ℕ) (b c : Bool) (i : Fin k) :
    Cube.sign b (axisOffset j c i) = axisOffset j (xor b c) i := by
  cases b <;> cases c <;> simp [Cube.sign, axisOffset]

theorem mem_groupSites_add (k j : ℕ) (p t x : Site) :
    x ∈ groupSites k j p ↔ x + t ∈ groupSites k j (p + t) := by
  simp only [mem_groupSites, add_right_comm p t, add_right_cancel_iff]

private theorem cube_mem {k j : ℕ} {p x : Site} (a : Cube) (hx : x ∈ groupSites k j p) :
    a.site x ∈ groupSites k j (a.site p) := by
  obtain ⟨d, b, i, rfl⟩ := mem_groupSites.mp hx
  apply mem_groupSites.mpr
  exact ⟨a.axis.symm d, xor (a.reverse (a.axis.symm d)) b, i,
    by rw [site_add, site_single, sign_offset]⟩

theorem mem_groupSites_cube (k j : ℕ) (p : Site) (a : Cube) (x : Site) :
    x ∈ groupSites k j p ↔ a.site x ∈ groupSites k j (a.site p) := by
  refine ⟨cube_mem a, fun hx => ?_⟩
  have hh := cube_mem a⁻¹ hx
  change a.site.symm (a.site x) ∈ groupSites k j (a.site.symm (a.site p)) at hh
  simpa only [Equiv.symm_apply_apply] using hh

private theorem map_eq_of_mem {s t : Finset Site} (e : Equiv.Perm Site)
    (he : ∀ x, x ∈ s ↔ e x ∈ t) : s.map e.toEmbedding = t := by
  ext y
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (he x).mp hx
  · intro hy
    exact ⟨e.symm y, (he _).mpr (by rwa [Equiv.apply_symm_apply]), e.apply_symm_apply y⟩

theorem groupSites_add (k j : ℕ) (p t : Site) :
    (groupSites k j p).map (Equiv.addRight t).toEmbedding = groupSites k j (p + t) :=
  map_eq_of_mem _ (mem_groupSites_add k j p t)

theorem groupSites_cube (k j : ℕ) (p : Site) (a : Cube) :
    (groupSites k j p).map a.site.toEmbedding = groupSites k j (a.site p) :=
  map_eq_of_mem _ (mem_groupSites_cube k j p a)

theorem bit_add (x t : Site) (σ : SpinConfiguration) :
    bit x (fun y => σ (y + t)) = bit (x + t) σ := by
  have he (u : Site) : x - u + t = x + t - u := by
    rw [sub_eq_add_neg, add_right_comm, sub_eq_add_neg]
  have hb : balanced x (fun y => σ (y + t)) ↔ balanced (x + t) σ := by
    simp only [balanced, add_right_comm x _ t, he]
  simp only [bit, hb, spinValue]

theorem balanced_cube (x : Site) (a : Cube) (σ : SpinConfiguration) :
    balanced x (σ ∘ a.site) ↔ balanced (a.site x) σ := by
  have he (i : Fin 3) :
      σ (a.site (x + Pi.single (a.axis i) 1)) ≠ σ (a.site (x - Pi.single (a.axis i) 1)) ↔
        σ (a.site x + Pi.single i 1) ≠ σ (a.site x - Pi.single i 1) := by
    rw [site_add, site_sub, site_single, Equiv.symm_apply_apply]
    cases a.reverse i
    · rfl
    · rw [show Cube.sign true (1 : ℤ) = -1 from rfl, Pi.single_neg, ← sub_eq_add_neg,
        sub_neg_eq_add]
      exact ne_comm
  constructor
  · intro h i
    exact (he i).mp (h (a.axis i))
  · intro h i
    have hh := (he (a.axis.symm i)).mpr (h _)
    rw [Equiv.apply_symm_apply] at hh
    exact hh

theorem bit_cube (x : Site) (a : Cube) (σ : SpinConfiguration) :
    bit x (σ ∘ a.site) = bit (a.site x) σ := by
  simp only [bit, balanced_cube, spinValue, Function.comp_apply]

theorem weightOf_add (k n : ℕ) (p t : Site) (σ : SpinConfiguration) :
    weightOf (fun j => groupSites k j p) n (fun x => σ (x + t)) =
      weightOf (fun j => groupSites k j (p + t)) n σ := by
  refine Finset.prod_congr rfl fun j _ => congrArg (1 - ·) ?_
  exact Finset.prod_equiv (Equiv.addRight t) (mem_groupSites_add k j p t) fun x _ => bit_add x t σ

theorem weightOf_cube (k n : ℕ) (p : Site) (a : Cube) (σ : SpinConfiguration) :
    weightOf (fun j => groupSites k j p) n (σ ∘ a.site) =
      weightOf (fun j => groupSites k j (a.site p)) n σ := by
  refine Finset.prod_congr rfl fun j _ => congrArg (1 - ·) ?_
  exact Finset.prod_equiv a.site (mem_groupSites_cube k j p a) fun x _ => bit_cube x a σ

end StressTensor.IsingIII.Score.Sparse
end
