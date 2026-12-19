module

public import StressTensor.IsingIII.DoubleCone.Scalar
public import StressTensor.IsingIII.FieldIdentity.Polynomial

/-! The scalar chart acts letter by letter on local magnetic words.
Both directions preserve the word length, including the empty word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open UniqueCFT QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open FieldIdentity

open scoped Classical

#check @dite_eq_left
#check @List.map_reverse
#check @List.mem_reverse

/-- Total extension of the scalar pushforward. Its restriction to cone
windows is the given equivalence of compact tests. -/
def magneticPush (Δ : ℝ) (f : RealTest) : RealTest :=
  if hf : Window.Local cone f then (scalarEquiv Δ ⟨f, hf⟩).val else 0

/-- The inverse change of scalar windows, extended by zero. -/
def magneticPull (Δ : ℝ) (f : RealTest) : RealTest :=
  if hf : Window.Local wedge f then ((scalarEquiv Δ).symm ⟨f, hf⟩).val else 0

variable {f : RealTest} {v : List RealTest} {R : WightmanFamily 2}

theorem magneticPush_eq (Δ : ℝ) (hf : Window.Local cone f) :
    magneticPush Δ f = (scalarEquiv Δ ⟨f, hf⟩).val := by
  rw [magneticPush, dite_eq_left hf]

theorem magneticPull_eq (Δ : ℝ) (hf : Window.Local wedge f) :
    magneticPull Δ f = ((scalarEquiv Δ).symm ⟨f, hf⟩).val := by
  rw [magneticPull, dite_eq_left hf]

theorem magneticPush_local (Δ : ℝ) (hf : Window.Local cone f) :
    Window.Local wedge (magneticPush Δ f) := by
  rw [magneticPush_eq Δ hf]
  exact (scalarEquiv Δ ⟨f, hf⟩).property

theorem magneticPull_local (Δ : ℝ) (hf : Window.Local wedge f) :
    Window.Local cone (magneticPull Δ f) := by
  rw [magneticPull_eq Δ hf]
  exact ((scalarEquiv Δ).symm ⟨f, hf⟩).property

theorem magneticPush_apply (Δ : ℝ) (hf : Window.Local cone f) {x : Point 2} (hx : x ∈ cone) :
    magneticPush Δ f (g x) = scale x ^ (Δ - 3) * f x := by
  rw [magneticPush_eq Δ hf]
  exact scalarEquiv_apply Δ _ hx

theorem magneticPull_apply (Δ : ℝ) (hf : Window.Local wedge f) {y : Point 2} (hy : y ∈ wedge) :
    magneticPull Δ f (gInv y) = invScale y ^ (Δ - 3) * f y := by
  rw [magneticPull_eq Δ hf]
  exact scalarEquiv_symm_apply Δ _ hy

theorem magneticPull_push (Δ : ℝ) (hf : Window.Local cone f) :
    magneticPull Δ (magneticPush Δ f) = f := by
  rw [magneticPush_eq Δ hf, magneticPull_eq Δ (scalarEquiv Δ ⟨f, hf⟩).property]
  exact congrArg Subtype.val ((scalarEquiv Δ).symm_apply_apply ⟨f, hf⟩)

theorem magneticPush_pull (Δ : ℝ) (hf : Window.Local wedge f) :
    magneticPush Δ (magneticPull Δ f) = f := by
  rw [magneticPull_eq Δ hf, magneticPush_eq Δ ((scalarEquiv Δ).symm ⟨f, hf⟩).property]
  exact congrArg Subtype.val ((scalarEquiv Δ).apply_symm_apply ⟨f, hf⟩)

theorem push_word (Δ : ℝ) (hv : LocalWord cone v) :
    LocalWord wedge (v.map (magneticPush Δ)) := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  exact magneticPush_local Δ (hv f hf)

theorem pull_word (Δ : ℝ) (hv : LocalWord wedge v) :
    LocalWord cone (v.map (magneticPull Δ)) := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  exact magneticPull_local Δ (hv f hf)

theorem pull_push_word (Δ : ℝ) (hv : LocalWord cone v) :
    (v.map (magneticPush Δ)).map (magneticPull Δ) = v := by
  rw [List.map_map]
  exact (List.map_congr_left (g := id) fun f hf => magneticPull_push Δ (hv f hf)).trans
    (List.map_id v)

theorem push_pull_word (Δ : ℝ) (hv : LocalWord wedge v) :
    (v.map (magneticPull Δ)).map (magneticPush Δ) = v := by
  rw [List.map_map]
  exact (List.map_congr_left (g := id) fun f hf => magneticPush_pull Δ (hv f hf)).trans
    (List.map_id v)

theorem push_word_onto (Δ : ℝ) (hv : LocalWord wedge v) :
    ∃ u, LocalWord cone u ∧ u.map (magneticPush Δ) = v :=
  ⟨_, pull_word Δ hv, push_pull_word Δ hv⟩

theorem pull_word_onto (Δ : ℝ) (hv : LocalWord cone v) :
    ∃ u, LocalWord wedge u ∧ u.map (magneticPull Δ) = v :=
  ⟨_, push_word Δ hv, pull_push_word Δ hv⟩

/-- The action is only prescribed on magnetic words supported in the cone. -/
def ActsOnWords (Δ : ℝ) (V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R) : Prop :=
  ∀ v : List RealTest, LocalWord cone v →
    V (GNS.vector R v) = GNS.vector R (v.map (magneticPush Δ))

variable {Δ : ℝ} {V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R}

theorem ActsOnWords.vacuum (hV : ActsOnWords Δ V) :
    V (GNS.vacuum R) = GNS.vacuum R :=
  hV [] (by intro f hf; contradiction)

theorem ActsOnWords.pullback (hV : ActsOnWords Δ V) {u : List RealTest} (hu : LocalWord wedge u) :
    V (GNS.vector R (u.map (magneticPull Δ))) = GNS.vector R u := by
  rw [hV _ (pull_word Δ hu), push_pull_word Δ hu]

theorem ActsOnWords.inverse (hV : ActsOnWords Δ V) {u : List RealTest} (hu : LocalWord wedge u) :
    V.symm (GNS.vector R u) = GNS.vector R (u.map (magneticPull Δ)) :=
  V.symm_apply_eq.mpr (hV.pullback hu).symm

/-- One local preimage works simultaneously for a word and its reverse. -/
theorem ActsOnWords.pullback_pair (hV : ActsOnWords Δ V) {u : List RealTest}
    (hu : LocalWord wedge u) :
    ∃ v, LocalWord cone v ∧ V (GNS.vector R v) = GNS.vector R u ∧
      V (GNS.vector R v.reverse) = GNS.vector R u.reverse := by
  refine ⟨u.map (magneticPull Δ), pull_word Δ hu, hV.pullback hu, ?_⟩
  have hr : LocalWord wedge u.reverse := fun f hf => hu f (List.mem_reverse.mp hf)
  simpa only [List.map_reverse] using hV.pullback hr

#check @magneticPush
#print axioms magneticPush
#check @magneticPull
#print axioms magneticPull
#check @magneticPush_local
#print axioms magneticPush_local
#check @magneticPull_local
#print axioms magneticPull_local
#check @magneticPush_apply
#print axioms magneticPush_apply
#check @magneticPull_apply
#print axioms magneticPull_apply
#check @magneticPull_push
#print axioms magneticPull_push
#check @magneticPush_pull
#print axioms magneticPush_pull
#check @push_word
#print axioms push_word
#check @pull_word
#print axioms pull_word
#check @pull_push_word
#print axioms pull_push_word
#check @push_pull_word
#print axioms push_pull_word
#check @push_word_onto
#print axioms push_word_onto
#check @pull_word_onto
#print axioms pull_word_onto
#check @ActsOnWords
#print axioms ActsOnWords
#check @ActsOnWords.vacuum
#print axioms ActsOnWords.vacuum
#check @ActsOnWords.pullback
#print axioms ActsOnWords.pullback
#check @ActsOnWords.inverse
#print axioms ActsOnWords.inverse
#check @ActsOnWords.pullback_pair
#print axioms ActsOnWords.pullback_pair

end StressTensor.IsingIII.DoubleCone
end
