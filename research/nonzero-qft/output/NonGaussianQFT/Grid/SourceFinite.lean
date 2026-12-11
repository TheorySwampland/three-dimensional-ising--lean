module

public import NonGaussianQFT.Grid.SourceObs
public import NonGaussianQFT.Current.Survival

/-! Unnormalized source-component observables on a finite lattice domain.
Absence of either endpoint gives the zero functional. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open RandomCurrent

/-- Pull a lattice observable back to the graph of a domain containing both sites. -/
def sourceOn (D : Finset Site) (x y : ↥D) : Obs →ₗ[ℝ] ℝ where
  toFun F := (graph D).sourced Finset.univ x y
    (fun K => F (K.map (Function.Embedding.subtype _)))
  map_add' F H := by
    simp [Graph.sourced, Graph.two, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c F := by
    simp only [Graph.sourced, Finset.mem_univ, and_self, ite_true, Graph.two,
      Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A positive linear functional on observables of the full component of
the first endpoint, with total mass equal to the finite correlation. -/
def source (D : Finset Site) (x y : Site) : Obs →ₗ[ℝ] ℝ :=
  if hx : x ∈ D then
    if hy : y ∈ D then sourceOn D ⟨x, hx⟩ ⟨y, hy⟩ else 0
  else 0

variable {D W : Finset Site} {x y : Site} {F H : Obs}

theorem source_of_mem (hx : x ∈ D) (hy : y ∈ D) (F : Obs) :
    source D x y F = (graph D).sourced Finset.univ ⟨x, hx⟩ ⟨y, hy⟩
      (fun K => F (K.map (Function.Embedding.subtype _))) := by
  rw [source, dite_eq_left hx, dite_eq_left hy]
  rfl

theorem source_of_notMem (hxy : ¬ (x ∈ D ∧ y ∈ D)) : source D x y = 0 := by
  unfold source
  split_ifs <;> tauto

/-- Only components in the domain containing both labelled sites need to
be compared. This also covers coincident endpoints. -/
theorem source_mono_on (hFH : ∀ K ⊆ D, x ∈ K → y ∈ K → F K ≤ H K) :
    source D x y F ≤ source D x y H := by
  by_cases h : x ∈ D ∧ y ∈ D
  · rw [source_of_mem h.1 h.2, source_of_mem h.1 h.2]
    apply Graph.sourced_mono_on
    intro K _ hx hy
    refine hFH _ ?_ (Finset.mem_map.mpr ⟨_, hx, rfl⟩) (Finset.mem_map.mpr ⟨_, hy, rfl⟩)
    intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
    exact w.property
  · simp only [source_of_notMem h, LinearMap.zero_apply, le_refl]

theorem source_mono (hFH : ∀ K, F K ≤ H K) : source D x y F ≤ source D x y H :=
  source_mono_on fun K _ _ _ => hFH K

theorem source_nonneg (hf : ∀ K, 0 ≤ F K) : 0 ≤ source D x y F := by
  rw [← map_zero (source D x y)]
  exact source_mono hf

theorem source_congr_on (hFH : ∀ K ⊆ D, x ∈ K → y ∈ K → F K = H K) :
    source D x y F = source D x y H :=
  le_antisymm (source_mono_on fun K h hx hy => (hFH K h hx hy).le)
    (source_mono_on fun K h hx hy => (hFH K h hx hy).ge)

theorem source_one (D : Finset Site) (x y : Site) : source D x y (fun _ => 1) = G D x y := by
  by_cases hx : x ∈ D
  · by_cases hy : y ∈ D
    · rw [source_of_mem hx hy, Graph.sourced_one, G_of_mem hx hy]
      simp [Graph.corrIn]
    · simp [source, G, hy]
  · simp [source, G, hx]

theorem source_const_mul (D : Finset Site) (x y : Site) (c : ℝ) (F : Obs) :
    source D x y (fun A => c * F A) = c * source D x y F := map_smul (source D x y) c F

theorem source_add (D : Finset Site) (x y : Site) (F H : Obs) :
    source D x y (fun A => F A + H A) = source D x y F + source D x y H :=
  map_add (source D x y) F H

theorem source_sum (D : Finset Site) (x y : Site) {ι : Type*} (S : Finset ι) (f : ι → Obs) :
    source D x y (fun A => ∑ i ∈ S, f i A) = ∑ i ∈ S, source D x y (f i) := by
  simp only [← Finset.sum_apply, map_sum]

/-- The source component misses a prescribed set exactly with the mass of
the surviving two-point function obtained by vacuum disclosure. -/
theorem source_avoids (hw : W ⊆ D) (x y : Site) :
    source D x y (avoids W) = survival D W x y := by
  by_cases h : x ∈ D ∧ y ∈ D
  · rw [source_of_mem h.1 h.2]
    have hs := survival_inside hw (Finset.Subset.refl D) ⟨x, h.1⟩ ⟨y, h.2⟩
    rw [(graph D).survival_eq_sourced (inside_mono D hw), inside_self] at hs
    refine Eq.trans ?_ hs
    congr 1
    funext K
    have hd : Disjoint (K.map (Function.Embedding.subtype _)) W ↔ Disjoint K (inside D W) := by
      rw [Finset.disjoint_left, Finset.disjoint_left]
      constructor
      · intro hn a ha hw'
        exact hn (Finset.mem_map.mpr ⟨a, ha, rfl⟩) (mem_inside.mp hw')
      · intro hn a ha hw'
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
        exact hn hb (mem_inside.mpr hw')
    exact if_congr hd rfl rfl
  · rw [source_of_notMem h, LinearMap.zero_apply, survival]
    symm
    refine Finset.sum_eq_zero fun U _ => ?_
    by_cases hx : x ∈ D \ U
    · have hy : y ∉ D \ U := fun hy => h ⟨Finset.sdiff_subset hx, Finset.sdiff_subset hy⟩
      simp [G, hy]
    · simp [G, hx]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
