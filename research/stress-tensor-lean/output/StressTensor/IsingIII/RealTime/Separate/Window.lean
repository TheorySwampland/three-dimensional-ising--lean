module

public import StressTensor.IsingIII.RealTime.Separate.Geometry
public import StressTensor.IsingIII.RealTime.Tensor
public import UniqueCFT.Conformal.Spectrum.LocalCover

/-! Pass from opposite wedges to separated compact supports using
finite real Schwartz decompositions. The first support is subdivided
after selecting a common neighborhood against the second compact set.
Each piece can then use its own decomposition of the second test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Separate

open Filter Set UniqueCFT UniqueCFT.Geometry UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTModel.Ising3D

theorem against_compact {x : Point 2} {K : Set (Point 2)} (hc : IsCompact K)
    (hs : ∀ y ∈ K, Spacelike (x-y)) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ K, ∃ (e : Circle) (b : Point 2),
      U ⊆ Schur.region e b ∧ y ∈ Schur.opposite e b := by
  refine hc.induction_on (p := fun T => ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ T,
    ∃ (e : Circle) (b : Point 2), U ⊆ Schur.region e b ∧ y ∈ Schur.opposite e b) ?_ ?_ ?_ ?_
  · exact ⟨univ,isOpen_univ,mem_univ _,fun _ hy => hy.elim⟩
  · rintro _ _ ht ⟨U,ho,hx,h⟩
    exact ⟨U,ho,hx,fun y hy => h y (ht hy)⟩
  · rintro _ _ ⟨U,ho,hx,h⟩ ⟨V,hv,hy,k⟩
    refine ⟨U ∩ V,ho.inter hv,⟨hx,hy⟩,?_⟩
    rintro y (hu|hw)
    · obtain ⟨e,b,h₁,h₂⟩ := h y hu
      exact ⟨e,b,inter_subset_left.trans h₁,h₂⟩
    · obtain ⟨e,b,h₁,h₂⟩ := k y hw
      exact ⟨e,b,inter_subset_right.trans h₁,h₂⟩
  · intro y hy
    obtain ⟨e,b,hx,hw⟩ := spacelike_iff.mp (hs y hy)
    exact ⟨Schur.opposite e b,mem_nhdsWithin_of_mem_nhds ((open_opposite e b).mem_nhds hw),
      Schur.region e b,open_region e b,hx,fun _ hz => ⟨e,b,Subset.rfl,hz⟩⟩

theorem compact_zero : HasCompactSupport (⇑(0 : RealTest)) := HasCompactSupport.zero

theorem compact_add {f g : RealTest}
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    HasCompactSupport (⇑(f+g)) := hf.add hg

theorem test_induction {P : RealTest → Prop} {f : RealTest} (hf : HasCompactSupport (⇑f))
    (hz : P 0)
    (ha : ∀ u v : RealTest, HasCompactSupport (⇑u) → HasCompactSupport (⇑v) → P u → P v → P (u+v))
    (hl : ∀ x ∈ tsupport (⇑f), ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ u, Edge.Supported U u → P u) :
    P f := by
  choose U ho hx hu using fun x : ↥(tsupport (⇑f)) => hl _ x.property
  obtain ⟨s,g,he,hg⟩ := Edge.split_test hf Subset.rfl U ho hx
  rw [he]
  let Q := fun u : RealTest => HasCompactSupport (⇑u) ∧ P u
  exact (Finset.sum_induction g Q (fun u v h₁ h₂ =>
    ⟨compact_add h₁.1 h₂.1,ha u v h₁.1 h₂.1 h₁.2 h₂.2⟩) ⟨compact_zero,hz⟩
    (fun i _ => ⟨(hg i).1,hu i.val (g i) (hg i)⟩) (s := Finset.univ)).2

variable {E : Type*} [AddCommGroup E]

private theorem zero_test {A : RealTest → E}
    (ha : ∀ u v : RealTest, HasCompactSupport (⇑u) → HasCompactSupport (⇑v) →
      A (u+v) = A u + A v) : A 0 = 0 := by
  have he := ha 0 0 compact_zero compact_zero
  rw [zero_add] at he
  exact (add_left_cancel ((add_zero _).trans he)).symm

/-- Separate additivity on compact real tests suffices. The wedge pair
can depend on both support points. -/
theorem of_wedge (A : RealTest → RealTest → E)
    (hl : ∀ f f' g : RealTest, HasCompactSupport (⇑f) → HasCompactSupport (⇑f') →
      HasCompactSupport (⇑g) → A (f+f') g = A f g + A f' g)
    (hr : ∀ f g g' : RealTest, HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
      HasCompactSupport (⇑g') → A f (g+g') = A f g + A f g')
    (hw : ∀ (f g : RealTest) (e : Circle) (b : Point 2),
      Edge.Supported (Schur.region e b) f → Edge.Supported (Schur.opposite e b) g →
      A f g = 0)
    (f g : RealTest) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (hs : Edge.Separated f g) : A f g = 0 := by
  apply test_induction (P := fun u => A u g = 0) hf
  · exact zero_test (A := fun u => A u g) (fun u v hu hv => hl u v g hu hv hg)
  · intro u v hu hv h₁ h₂
    rw [hl u v g hu hv hg,h₁,h₂,add_zero]
  intro x hx
  obtain ⟨U,ho,hu,h⟩ := against_compact hg.isCompact (hs x hx)
  refine ⟨U,ho,hu,?_⟩
  intro u hU
  apply test_induction (P := fun v => A u v = 0) hg
  · exact zero_test (A := A u) (fun v w hv hw => hr u v w hU.1 hv hw)
  · intro v w hv hw h₁ h₂
    rw [hr u v w hU.1 hv hw,h₁,h₂,add_zero]
  intro y hy
  obtain ⟨e,b,h₁,h₂⟩ := h y hy
  exact ⟨Schur.opposite e b,open_opposite e b,h₂,fun v hv => hw u v e b (hU.mono h₁) hv⟩

/-- Put a scalar test into one component of a tensor test. -/
def singleTest (i : Index) (f : RealTest) : Window := Pi.single i f

theorem single_add (i : Index) (f g : RealTest) :
    singleTest i (f+g) = singleTest i f + singleTest i g :=
  Pi.single_add _ _ _

theorem single_support (i : Index) {U : Set (Point 2)} {f : RealTest}
    (hf : Edge.Supported U f) (j : Index) : Edge.Supported U (singleTest i f j) := by
  rw [singleTest, Pi.single_apply]
  split
  · exact hf
  · refine ⟨compact_zero,?_⟩
    change tsupport (0 : Point 2 → ℝ) ⊆ U
    rw [tsupport_zero]
    exact empty_subset _

theorem single_compact (i : Index) {f : RealTest} (hf : HasCompactSupport (⇑f))
    (j : Index) : HasCompactSupport (⇑(singleTest i f j)) :=
  (single_support i (U := univ) ⟨hf,subset_univ _⟩ j).1

theorem single_decomp (f : Window) : ∑ i, singleTest i (f i) = f := by
  funext i
  rw [Finset.sum_apply]
  exact Fintype.sum_pi_single i f

private theorem window_zero (A : Window → E)
    (ha : ∀ u v : Window, (∀ i, HasCompactSupport (⇑(u i))) →
      (∀ i, HasCompactSupport (⇑(v i))) → A (u+v) = A u + A v)
    (f : Window) (hf : ∀ i, HasCompactSupport (⇑(f i)))
    (hs : ∀ i, A (singleTest i (f i)) = 0) : A f = 0 := by
  let Q := fun u : Window => (∀ i, HasCompactSupport (⇑(u i))) ∧ A u = 0
  have hz : Q 0 := by
    have he := ha 0 0 (fun _ => compact_zero) (fun _ => compact_zero)
    rw [zero_add] at he
    exact ⟨fun _ => compact_zero,(add_left_cancel ((add_zero _).trans he)).symm⟩
  have hadd (u v : Window) (hu : Q u) (hv : Q v) : Q (u+v) := by
    refine ⟨fun i => compact_add (hu.1 i) (hv.1 i),?_⟩
    rw [ha u v hu.1 hv.1,hu.2,hv.2,add_zero]
  have hsum : Q (∑ i, singleTest i (f i)) :=
    Finset.sum_induction (fun i => singleTest i (f i)) Q hadd hz
      (fun i _ => ⟨single_compact i (hf i),hs i⟩)
  rw [single_decomp] at hsum
  exact hsum.2

/-- Reduction of mixed tensor and scalar locality to opposite wedges.
Only additivity on compactly supported tests is used. -/
theorem window_test (A : Window → RealTest → E)
    (hl : ∀ (f f' : Window) (g : RealTest),
      (∀ i, HasCompactSupport (⇑(f i))) → (∀ i, HasCompactSupport (⇑(f' i))) →
      HasCompactSupport (⇑g) → A (f+f') g = A f g + A f' g)
    (hr : ∀ (f : Window) (g g' : RealTest),
      (∀ i, HasCompactSupport (⇑(f i))) → HasCompactSupport (⇑g) →
      HasCompactSupport (⇑g') → A f (g+g') = A f g + A f g')
    (hw : ∀ (f : Window) (g : RealTest) (e : Circle) (b : Point 2),
      (∀ i, Edge.Supported (Schur.region e b) (f i)) →
      Edge.Supported (Schur.opposite e b) g → A f g = 0)
    (f : Window) (g : RealTest)
    (hf : ∀ i, HasCompactSupport (⇑(f i))) (hg : HasCompactSupport (⇑g))
    (hs : ∀ i, Edge.Separated (f i) g) : A f g = 0 := by
  refine window_zero (fun u => A u g) (fun u v hu hv => hl u v g hu hv hg) f hf ?_
  intro i
  refine of_wedge (fun u v => A (singleTest i u) v) ?_ ?_ ?_ (f i) g (hf i) hg (hs i)
  · intro u u' v hu hu' hv
    rw [single_add]
    exact hl _ _ _ (single_compact i hu) (single_compact i hu') hv
  · exact fun _ _ _ hu hv hv' => hr _ _ _ (single_compact i hu) hv hv'
  · exact fun _ _ e b hu hv => hw _ _ e b (single_support i hu) hv

/-- Pairwise spacelike separation of the component supports suffices.
There is no need for a single wedge separating the two entire windows. -/
theorem window_window (A : Window → Window → E)
    (hl : ∀ f f' g : Window,
      (∀ i, HasCompactSupport (⇑(f i))) → (∀ i, HasCompactSupport (⇑(f' i))) →
      (∀ i, HasCompactSupport (⇑(g i))) → A (f+f') g = A f g + A f' g)
    (hr : ∀ f g g' : Window,
      (∀ i, HasCompactSupport (⇑(f i))) → (∀ i, HasCompactSupport (⇑(g i))) →
      (∀ i, HasCompactSupport (⇑(g' i))) → A f (g+g') = A f g + A f g')
    (hw : ∀ (f g : Window) (e : Circle) (b : Point 2),
      (∀ i, Edge.Supported (Schur.region e b) (f i)) →
      (∀ i, Edge.Supported (Schur.opposite e b) (g i)) → A f g = 0)
    (f g : Window)
    (hf : ∀ i, HasCompactSupport (⇑(f i))) (hg : ∀ i, HasCompactSupport (⇑(g i)))
    (hs : ∀ i j, Edge.Separated (f i) (g j)) : A f g = 0 := by
  refine window_zero (A f) (fun u v hu hv => hr f u v hf hu hv) g hg ?_
  intro j
  refine window_test (fun u v => A u (singleTest j v)) ?_ ?_ ?_ f (g j) hf (hg j)
    (fun i => hs i j)
  · exact fun _ _ _ hu hu' hv => hl _ _ _ hu hu' (single_compact j hv)
  · intro u v v' hu hv hv'
    rw [single_add]
    exact hr _ _ _ hu (single_compact j hv) (single_compact j hv')
  · exact fun _ _ e b hu hv => hw _ _ e b hu (single_support j hv)

#check @open_region
#print axioms open_region
#check @open_opposite
#print axioms open_opposite
#check @opposite_eq
#print axioms opposite_eq
#check @null_spacelike
#print axioms null_spacelike
#check @null_motion
#print axioms null_motion
#check @spacelike_of_wedge
#print axioms spacelike_of_wedge
#check @spacelike_iff
#print axioms spacelike_iff
#check @separated_of_wedge
#print axioms separated_of_wedge
#check @against_compact
#print axioms against_compact
#check @compact_zero
#print axioms compact_zero
#check @compact_add
#print axioms compact_add
#check @test_induction
#print axioms test_induction
#check @of_wedge
#print axioms of_wedge
#check @singleTest
#print axioms singleTest
#check @single_add
#print axioms single_add
#check @single_support
#print axioms single_support
#check @single_compact
#print axioms single_compact
#check @single_decomp
#print axioms single_decomp
#check @window_test
#print axioms window_test
#check @window_window
#print axioms window_window

end StressTensor.IsingIII.RealTime.Separate
end
