module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Chart
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Sum

/-! A finite sum of short-distance channels. Each target space may
depend on the channel, so one selected energy can be read out without
combining it with the others. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {b : ℕ}

def Realized (b : ℕ) (δ : Gap κ) (K : Point κ → V) : Prop :=
  ∃ (C : V ≃L[ℝ] V) (f : Grid κ → V), Scheme b δ C f ∧ K = kernel b C f

theorem Scheme.contract [CompleteSpace V] {δ : Gap κ} {C : V ≃L[ℝ] V}
    {f : Grid κ → V} (h : Scheme b δ C f) {x : Point κ} (hx : x ∈ δ.region) :
    kernel b C f ((b:ℝ)⁻¹ • x) = C.symm (kernel b C f x) := by
  have hp := base_pos h.base
  have hu : (b:ℝ)⁻¹ • x ∈ δ.region := by
    change 0 < δ.val _
    rw [δ.scale _ (inv_pos.mpr hp)]
    exact mul_pos (inv_pos.mpr hp) hx
  have he := h.scale hu
  rw [smul_inv_smul₀ hp.ne'] at he
  rw [he,C.symm_apply_apply]

namespace Short

variable {ι α : Type*} {W : α → Type*} [Fintype α]
    [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
    {S : Set (Config ι)} {i : ι} {d M : ℕ}
    {K : Config (Option ι) → V} {T : ∀ a, Config ι → W a →L[ℝ] V}
    {G : ∀ a, Vector → W a}

def residue (i : ι) (K : Config (Option ι) → V)
    (T : ∀ a, Config ι → W a →L[ℝ] V) (G : ∀ a, Vector → W a)
    (y : Config (Option ι)) :=
  K y - ∑ a, T a (drop y) (G a (gap i y))

theorem residue_insert (i : ι) (K : Config (Option ι) → V)
    (T : ∀ a, Config ι → W a →L[ℝ] V) (G : ∀ a, Vector → W a)
    (x : Config ι) (s : Vector) :
    residue i K T G (insertAt i x s) =
      K (extend x (place x i+s)) - ∑ a, T a x (G a s) := by
  simp only [residue,gap_insert]
  rfl

variable [Fintype ι] [DecidableEq ι] [Nontrivial ι] [CompleteSpace V]
    [∀ a, CompleteSpace (W a)]

theorem residue_bounds (hS : IsCompact S) (hδ : S ⊆ (separation ι).region)
    (hk : Realized b (separation (Option ι)) K)
    (ht : ∀ a, Realized b (separation ι) (T a))
    (hg : ∀ a, Realized b (radial (Fin 3)) (G a)) :
    Bounds b S i (residue i K T G) := by
  obtain ⟨C,f,h,rfl⟩ := hk
  refine (view_id ι |>.bounds (separation_stable _) (full_covered i hS hδ) h).sub
    (Bounds.sum Finset.univ (fun a y => T a (drop y) (G a (gap i y))) ?_ h.base) h.base
  intro a _
  obtain ⟨U,u,hu,he⟩ := ht a
  obtain ⟨Y,g,hy,hg'⟩ := hg a
  rw [he,hg']
  exact (view_drop.bounds (separation_stable _) (drop_covered i hS hδ) hu).pair
    ((view_gap i).bounds (radial_stable _) (gap_covered S i) hy)

theorem expansion (hS : IsCompact S) (hδ : S ⊆ (separation ι).region)
    (hk : Realized b (separation (Option ι)) K)
    (ht : ∀ a, Realized b (separation ι) (T a))
    (hg : ∀ a, Realized b (radial (Fin 3)) (G a))
    (hd : 0 < d) (hu : Samples b d M S i (residue i K T G)) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x ∈ S, ∀ s : Vector, 0 < ‖s‖ → ‖s‖ < r →
      ‖K (extend x (place x i+s)) - ∑ a, T a x (G a s)‖ ≤ C*‖s‖^M := by
  have hb : 2 ≤ b := by obtain ⟨_,_,h,_⟩ := hk; exact h.base
  simpa only [residue_insert] using hu.result hb hd (residue_bounds hS hδ hk ht hg)

end Short
end UniqueCFT.Rigidity.Profile
end
