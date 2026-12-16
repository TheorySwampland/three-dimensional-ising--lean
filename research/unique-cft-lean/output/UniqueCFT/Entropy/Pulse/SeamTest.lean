module

public import UniqueCFT.Geometry.Pulse.SeamTest
public import UniqueCFT.Entropy.Pulse.SliceJoin

/-!
# Localizing tests on a tilted plane

Each of the two wedge algebras is generated, up to inclusion, by
the tests inside a planar development and operators commuting with a
smaller development. The same graph works on both sides of the cut.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {N : Net H} {a L : ℝ} {s : Rails a L} {F : Point ≃ₜ Point}

/-- Only covariance of inclusions of open-region algebras is required. -/
def Pushes (N : Net H) (F : Point ≃ₜ Point) : Prop :=
  ∀ U V, IsOpen U → IsOpen V → N.alg U ≤ N.alg V → N.alg (F '' U) ≤ N.alg (F '' V)

variable {D W U K : Set Point} {f : Slice}

/-- All points outside the compact causal test commute with the
measurement on D. -/
theorem Pushes.localize (h : Pushes N F) (hl : Local N.alg) (hp : Propagates N)
    (hF : ∀ p q, spacelike (F p) (F q) ↔ spacelike p q)
    (hd : IsOpen D) (hk : IsCompact K) (hi : D ⊆ K) (hw : IsOpen W)
    (hs : {q ∈ f.graph | ∃ p ∈ K, ¬spacelike p q} ⊆ W)
    (hu : IsOpen U) (hf : f.Stays (F ⁻¹' U))
    {T : VonNeumannAlgebra H} (ht : N.alg (U ∩ F '' W) ≤ T) :
    N.alg U ≤ join (meet (N.alg (F '' W)) T) (N.alg (F '' D)).commutant := by
  let V := {q | ∀ p ∈ K, spacelike q p}
  have hv : IsOpen V := isOpen_spacelike_family hk (f := id) continuous_id
  have hU := hu.preimage F.continuous
  have hj : N.alg (F ⁻¹' U) ≤ N.alg (((F ⁻¹' U) ∩ W) ∪ V) := by
    apply hp f _ _ hU ((hU.inter hw).union hv)
    intro p hpu q hq hn
    by_cases he : q ∈ W
    · exact Or.inl ⟨hf p hpu q hq hn,he⟩
    exact Or.inr (fun y hy => space_symm (of_not_not fun hq' =>
      he (hs ⟨hq,y,hy,hq'⟩)))
  have he := h _ _ hU ((hU.inter hw).union hv) hj
  rw [image_union, alg_union _ (F.isOpenMap _ (hU.inter hw)) (F.isOpenMap _ hv)] at he
  have hi' : U ⊆ F '' (F ⁻¹' U) := by
    intro x hx
    exact ⟨_, show F (F.symm x) ∈ U by simpa, F.apply_symm_apply _⟩
  refine (N.mono hi').trans (he.trans (join_mono (le_meet.mpr ⟨N.mono
    (image_mono inter_subset_right),le_trans (N.mono ?_) ht⟩) ?_))
  · rintro _ ⟨q,⟨hq,hr⟩,rfl⟩
    exact ⟨hq,mem_image_of_mem _ hr⟩
  apply hl _ _ (F.isOpenMap _ hd) (F.isOpenMap _ hv)
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  exact (hF _ _).mpr (space_symm (hq p (hi hp)))

/-- An operator localized to the inner window and commuting with all
available tests in the outer window is central on the first wedge. -/
theorem Pushes.center_of_tests (h : Pushes N F) (hl : Local N.alg) (hp : Propagates N)
    (hF : ∀ p q, spacelike (F p) (F q) ↔ spacelike p q)
    (hd : IsOpen D) (hk : IsCompact K) (hi : D ⊆ K) (hw : IsOpen W)
    (hs : {q ∈ f.graph | ∃ p ∈ K, ¬spacelike p q} ⊆ W)
    (hf : F.symm '' s.firstEdge ⊆ f.graph) {T : VonNeumannAlgebra H}
    (hu : N.alg (s.upper ∩ F '' W) ≤ T)
    (hv : N.alg (region s.g ∩ F '' W) ≤ T) :
    meet (N.alg (F '' D)) (meet (N.alg (F '' W))
      T).commutant ≤
      (join (N.alg s.upper) (N.alg (region s.g))).commutant := by
  have he := Rails.stays hF hf
  have hl' : join (N.alg s.upper) (N.alg (region s.g)) ≤
      join (meet (N.alg (F '' W)) T) (N.alg (F '' D)).commutant := by
    apply join_le.mpr
    constructor
    · exact h.localize hl hp hF hd hk hi hw hs s.open_upper he.1 hu
    exact h.localize hl hp hF hd hk hi hw hs (isOpen_region _) he.2 hv
  have hr := anti hl'
  rw [commutant_join,VonNeumannAlgebra.commutant_commutant] at hr
  exact fun _ hx => hr ⟨hx.2,hx.1⟩

theorem Pushes.center (h : Pushes N F) (hl : Local N.alg) (hp : Propagates N)
    (hF : ∀ p q, spacelike (F p) (F q) ↔ spacelike p q)
    (hd : IsOpen D) (hk : IsCompact K) (hi : D ⊆ K) (hw : IsOpen W)
    (hs : {q ∈ f.graph | ∃ p ∈ K, ¬spacelike p q} ⊆ W)
    (hf : F.symm '' s.firstEdge ⊆ f.graph) (hW : F '' W ⊆ s.lowerInterior) :
    meet (N.alg (F '' D)) (meet (N.alg (F '' W))
      (N.alg (s.channel ∪ s.upper))).commutant ≤
      (join (N.alg s.upper) (N.alg (region s.g))).commutant := by
  exact h.center_of_tests hl hp hF hd hk hi hw hs hf
    (N.mono (inter_subset_left.trans subset_union_right))
    (N.mono (fun _ hu => Or.inl ⟨hu.1,hW hu.2⟩))

end UniqueCFT.Entropy.Pulse
end
