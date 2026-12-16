module

public import UniqueCFT.Analysis.Rigidity.Ward.FinitePart
public import UniqueCFT.Analysis.Rigidity.Profile.Linear
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! A mesh suffices for identifying the finite part. Compact
neighborhoods allow the sampled points to remain in the same set
of uniform convergence, including at the boundary of a compact set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter Set
open Profile (Point Grid site cell)
open scoped Topology

variable {X ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem average_continuous [TopologicalSpace X] {T : Set X} {u : X → ℕ → V}
    (l : List ℝ) (h : ∀ᶠ n : ℕ in atTop, ContinuousOn (fun x => u x n) T) :
    ∀ᶠ n : ℕ in atTop, ContinuousOn (fun x => average l (u x) n) T := by
  induction l generalizing u with
  | nil => exact h
  | cons q l ih =>
    apply ih (u := fun x => (1-q)⁻¹ • difference q (u x))
    filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h] with n hn hn'
    exact (hn'.sub (hn.const_smul q)).const_smul (1-q)⁻¹

variable [Fintype ι] {b : ℕ} {U T : Set (Point ι)} {u : Point ι → ℕ → V}
    {f : Point ι → V}

def GridValue (b : ℕ) (U : Set (Point ι)) (u : Point ι → ℕ → V) (f : Point ι → V) : Prop :=
  ∀ (n : ℕ) (z : Grid ι), site b n z ∈ U →
    ∀ (l : List ℝ), 1 ∉ l → ∀ v, Tendsto (average l (u (site b n z))) atTop (𝓝 v) →
      f (site b n z) = v

theorem GridValue.part (h : GridValue b U u f) (hb : 2 ≤ b) (ho : IsOpen U)
    (hf : ContinuousOn f U)
    (hc : ∀ S : Set (Point ι), IsCompact S → S ⊆ U →
      ∀ᶠ n : ℕ in atTop, ContinuousOn (fun x => u x n) S)
    (hu : ∀ S : Set (Point ι), IsCompact S → S ⊆ U → ∃ g, FinitePart S u g)
    (hT : IsCompact T) (hδ : T ⊆ U) : FinitePart T u f := by
  obtain ⟨S,hS,hTS,hSU⟩ := exists_compact_between hT ho hδ
  obtain ⟨g,l,hl,hg⟩ := hu S hS hSU
  have ht := hg.continuousOn (average_continuous (u := u) l (hc S hS hSU)).frequently
  refine ⟨l,hl,(hg.mono (hTS.trans interior_subset)).congr_right ?_⟩
  intro x hx
  have hs := mem_interior_iff_mem_nhds.mp (hTS hx)
  have h₁ := (ht.continuousAt hs).tendsto.comp (Profile.site_tendsto hb x)
  have h₂ := ((hf.mono hSU).continuousAt hs).tendsto.comp (Profile.site_tendsto hb x)
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [(Profile.site_tendsto hb x).eventually
    (show ∀ᶠ y in 𝓝 x, y ∈ S from hs)] with n hn
  exact h n (cell b n x) (hSU hn) l hl _ (hg.tendsto_at hn)

end UniqueCFT.Rigidity.Ward
end
