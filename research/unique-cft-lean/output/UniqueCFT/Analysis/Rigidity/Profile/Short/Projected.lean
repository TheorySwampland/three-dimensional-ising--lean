module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Projection
import Mathlib.Tactic.Positivity

/-! Passing a finite sum of fixed projected observations through the short-distance limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short.Projection

open Filter Set

variable {ι α V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Fintype α]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : α → Type*} [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
    {b d M : ℕ} {S : Set (Config ι)} {i : ι} {r : ℝ}
    (K : Projection b (separation (Option ι)) V)
    (T : ∀ a, Projection b (separation ι) (W a →L[ℝ] V))
    (G : ∀ a, Projection b (radial (Fin 3)) (W a))

def native (i : ι) (n : ℕ) (z : Nodes ι) :=
  K.entry n z - ∑ a, (T a).entry n (dropGrid z) ((G a).entry n (gapGrid i z))

def observed (i : ι) (y : Config (Option ι)) :=
  residue i K.value (fun a => (T a).value) (fun a => (G a).value) y

def OnGrid (d M : ℕ) (S : Set (Config ι)) (i : ι) : Prop :=
  ∃ r D : ℝ, 0 < r ∧ 0 ≤ D ∧ ∀ᶠ j in zone b d S i r,
    ‖native K T G i (level d j.1) j.2.2‖ ≤ D/(scale b j)^(d*M)

theorem replace (hk : Located b d S i r (separation (Option ι)) id)
    (ht : Located b d S i r (separation ι) dropGrid)
    (hg : Located b d S i r (radial (Fin 3)) (gapGrid i)) :
    Rapid (zone b d S i r) (scale b) (fun j =>
      observed K T G i (position b d j) - native K T G i (level d j.1) j.2.2) := by
  have h₁ := (K.compare hk).2
  let R := fun a (j : Index ι) =>
    (T a).value (drop (position b d j)) ((G a).value (gap i (position b d j))) -
      (T a).entry (level d j.1) (dropGrid j.2.2)
        ((G a).entry (level d j.1) (gapGrid i j.2.2))
  have hh : ∀ᶠ j in zone b d S i r, 1 ≤ scale b j :=
    Eventually.of_forall fun _ => one_le_pow₀ (base_one K.base).le
  have hr (a : α) : Rapid (zone b d S i r) (scale b) (R a) := by
    obtain ⟨hu,hv⟩ := (T a).compare ht
    obtain ⟨ha,hb⟩ := (G a).compare hg
    have hu' := rapid_pair hh hu ha hv hb
    simpa only [R,position,site_dropGrid,site_gapGrid] using! hu'
  have hs := h₁.sub (Rapid.sum R hr)
  convert hs using 1
  funext j
  simp only [observed,residue,native,R,position,id_eq,Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm]

theorem samples (hS : IsCompact S) (hδ : S ⊆ (separation ι).region)
    (hd : 0 < d) (h : OnGrid K T G d M S i) :
    Samples b d M S i (observed K T G i) := by
  obtain ⟨a,E,ha,hE,he⟩ := h
  obtain ⟨u,hu,hw⟩ := locate_all hS hδ i K.base hd
  let r := min a u
  obtain ⟨hk,ht,hg⟩ := hw r (min_le_right _ _)
  obtain ⟨D,hD,hv⟩ := replace K T G hk ht hg (d*M)
  refine ⟨r,D+E,lt_min ha hu,add_nonneg hD hE,?_⟩
  have hb : ∀ᶠ j in zone b d S i r,
      ‖observed K T G i (position b d j)‖ ≤ (D+E)/(scale b j)^(d*M) := by
    filter_upwards [hv,he.filter_mono (zone_mono (min_le_left a u))] with j hj hl
    rw [add_div]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hj hl)
  exact eventually_zone.mp hb

theorem expansion_of_grid (hS : IsCompact S) (hδ : S ⊆ (separation ι).region)
    (hd : 0 < d) (h : OnGrid K T G d M S i) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x ∈ S, ∀ s : Vector, 0 < ‖s‖ → ‖s‖ < r →
      ‖K.value (extend x (place x i+s)) -
        ∑ a, (T a).value x ((G a).value s)‖ ≤ C*‖s‖^M :=
  by
    have hw : Bounds b S i (observed K T G i) := by
      refine (K.bounds (view_id ι) (separation_stable _) (full_covered i hS hδ)).sub
        (Bounds.sum Finset.univ (fun a y => (T a).value (drop y)
          ((G a).value (gap i y))) ?_ K.base) K.base
      intro a _
      exact ((T a).bounds view_drop (separation_stable _) (drop_covered i hS hδ)).pair
        ((G a).bounds (view_gap i) (radial_stable _) (gap_covered S i))
    simpa only [observed,residue_insert] using (samples K T G hS hδ hd h).result K.base hd hw

end UniqueCFT.Rigidity.Profile.Short.Projection
end
