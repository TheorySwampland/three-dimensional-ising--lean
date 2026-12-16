module

public import UniqueCFT.Lattice.Strip.Window.Localization
public import UniqueCFT.Lattice.Strip.Window.Keep.Exterior
public import UniqueCFT.Lattice.Strip.Window.OuterPanel

/-! Outer localization for finite records of the actual critical plane.
A comparison word may occupy the intermediate cores, while the density
uses the two larger buffered cores. All geometric and probabilistic
approximations are made after fixing the positive margins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki Planar QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Coupling (globalGerm)
open Likelihood (planarPoint)

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) (D : Records μ)
    {A B : Set ℂ} {u v i j : Planar.Patch} {P : ℕ → Pair}

theorem Germ.outer_restriction
    (hA : closure A ⊆ u.core) (hB : closure B ⊆ v.core)
    (hu : closure u.window ⊆ i.core) (hv : closure v.window ⊆ j.core)
    (hd : Disjoint (closure i.window) (closure j.window))
    {V : ℕ → Finset PlaneSite}
    (hvol : ∀ n, i.windowSites r.limit.1 n ∪ j.windowSites r.limit.1 n ⊆ V n)
    (hV : Germ.Exhausts a V)
    (ha : ∀ n, ∀ x ∈ (P n).first, planarPoint (a n) x ∈ A)
    (hb : ∀ n, ∀ x ∈ (P n).second, planarPoint (a n) x ∈ B) :
    OuterTrials (fun n => (P n).restricted ν (V n)) (vacuum globalGerm μ.toMeasure)
      (D.net i.window) (D.net j.window) := by
  let Q := Buffer.pair r.limit.1 i j hd
  have hs : ∀ n, (P n).first ⊆ (Q n).first := fun n x hx =>
    (i.mem_coreSites r.limit.1 n x).mpr
      (hu (subset_closure (u.inside (hA (subset_closure (ha n x hx))))))
  have ht : ∀ n, (P n).second ⊆ (Q n).second := fun n x hx =>
    (j.mem_coreSites r.limit.1 n x).mpr
      (hv (subset_closure (v.inside (hB (subset_closure (hb n x hx))))))
  rw [D.unique_of_limit (ν := ν) r.limit (Records.ofRealization r)]
  exact Germ.outer_of_words r hA hB hu hv hd hvol hV hs ht
    (Germ.actual_exterior_words_on r (Buffer.patches r.limit.1 i j hd V hvol) hV hs ht
      (.of_forall ha) (.of_forall hb))

include r in
theorem localization :
    PatchLocalization a (vacuum globalGerm μ.toMeasure) D.net := by
  apply PatchLocalization.of_patch
  intro k hk P i j hd u v hu hv A B _ _ hA hB ha hb
  apply Locates.of_restrictions ν
  intro φ hφ w
  let s := r.comp (hk.comp hφ).tendsto_atTop
  obtain ⟨V, hw, hV⟩ := Germ.exists_exhaustion s.limit.1
    (fun n => w n ∪ (i.windowSites s.limit.1 n ∪ j.windowSites s.limit.1 n))
  refine ⟨id, V, strictMono_id, fun n => Finset.subset_union_left.trans (hw n), ?_⟩
  exact Germ.outer_restriction s D (P := P ∘ φ) hA hB hu hv hd
    (fun n => Finset.subset_union_right.trans (hw n)) hV
    (fun n => ha (φ n)) (fun n => hb (φ n))

variable (hμ : IsSubsequentialScalingLimit ν p a μ)

include hμ in
theorem localization_of_limit :
    PatchLocalization a (vacuum globalGerm μ.toMeasure) D.net :=
  PatchLocalization.of_realizations (ν := ν) hμ D
    (fun _ _ s => localization s (Records.ofRealization s))

include hμ in
theorem physical_trials {K : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ha : ∀ᶠ n in atTop, a n = (K n)⁻¹) :
    Trials (vacuum globalGerm μ.toMeasure) D.net K :=
  trials_of_limit (ν := ν) hμ D hK ha (localization_of_limit (ν := ν) D hμ)


end UniqueCFT.StripWindow
end
