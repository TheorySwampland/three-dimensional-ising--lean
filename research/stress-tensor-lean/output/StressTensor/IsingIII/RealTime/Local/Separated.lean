module

public import StressTensor.IsingIII.RealTime.Local.Controlled
public import StressTensor.IsingIII.RealTime.Boundary.Wedge
public import StressTensor.IsingIII.RealTime.Separate.Window

/-! Locality of the real stress tensor on the original magnetic Hilbert
space, with complex single-component tests. First separate the two supports by a wedge, then use finite
partitions on compact pairs. Finally pass to arbitrary real Schwartz
windows by support-preserving truncation and closedness of the graphs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Local

open Filter UniqueCFT.GNS.Spectrum
open scoped Topology
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) {x : GNS.space R}

theorem tensor_magnetic (f : Window) (g : RealTest) (e : Circle) (b : Point 2)
    (hf : ∀ i, Edge.Supported (Schur.region e b) (f i))
    (hg : Edge.Supported (Schur.opposite e b) g) (hx : Smooth R x) :
    D.tensorField M f (Chain.magneticField h ha M (complexify g) x) =
      Chain.magneticField h ha M (complexify g) (D.tensorField M f x) :=
  tensor_magnetic_of_affiliated D M f g e b (D.wedge_affiliated M f e b hf) hg hx

theorem tensor_tensor (f g : Window) (e : Circle) (b : Point 2)
    (hf : ∀ i, Edge.Supported (Schur.region e b) (f i))
    (hg : ∀ j, Edge.Supported (Schur.opposite e b) (g j)) (hx : Smooth R x) :
    D.tensorField M f (D.tensorField M g x) = D.tensorField M g (D.tensorField M f x) := by
  refine tensor_tensor_of_affiliated D M f g e b (D.wedge_affiliated M f e b hf) ?_ hx
  rw [Separate.opposite_eq e b] at hg ⊢
  exact D.wedge_affiliated M g (-e) b hg

theorem tensor_magnetic_compact (f : Window) (g : RealTest)
    (hf : ∀ i, HasCompactSupport (⇑(f i))) (hg : HasCompactSupport (⇑g))
    (hs : ∀ i, Edge.Separated (f i) g) (hx : Smooth R x) :
    D.tensorField M f (Chain.magneticField h ha M (complexify g) x) =
      Chain.magneticField h ha M (complexify g) (D.tensorField M f x) := by
  let A (u : Window) (v : RealTest) :=
    D.tensorField M u (Chain.magneticField h ha M (complexify v) x) -
      Chain.magneticField h ha M (complexify v) (D.tensorField M u x)
  refine sub_eq_zero.mp (Separate.window_test A ?_ ?_ ?_ f g hf hg hs)
  · intro u u' v _ _ _
    dsimp only [A]
    rw [tensor_add D M u u' (Chain.magneticField_smooth h ha M _ hx),
      tensor_add D M u u' hx, magnetic_vector_add h ha M v
        (D.tensor_smooth M u hx) (D.tensor_smooth M u' hx), add_sub_add_comm]
  · intro u v v' _ _ _
    dsimp only [A]
    rw [magnetic_add h ha M v v' hx, magnetic_add h ha M v v' (D.tensor_smooth M u hx),
      tensor_vector_add D M u (Chain.magneticField_smooth h ha M _ hx)
        (Chain.magneticField_smooth h ha M _ hx), add_sub_add_comm]
  · intro u v e b hu hv
    exact sub_eq_zero.mpr (tensor_magnetic D M u v e b hu hv hx)

theorem tensor_tensor_compact (f g : Window)
    (hf : ∀ i, HasCompactSupport (⇑(f i))) (hg : ∀ j, HasCompactSupport (⇑(g j)))
    (hs : ∀ i j, Edge.Separated (f i) (g j)) (hx : Smooth R x) :
    D.tensorField M f (D.tensorField M g x) = D.tensorField M g (D.tensorField M f x) := by
  let A (u v : Window) :=
    D.tensorField M u (D.tensorField M v x) - D.tensorField M v (D.tensorField M u x)
  refine sub_eq_zero.mp (Separate.window_window A ?_ ?_ ?_ f g hf hg hs)
  · intro u u' v _ _ _
    dsimp only [A]
    rw [tensor_add D M u u' (D.tensor_smooth M v hx), tensor_add D M u u' hx,
      tensor_vector_add D M v (D.tensor_smooth M u hx) (D.tensor_smooth M u' hx),
      add_sub_add_comm]
  · intro u v v' _ _ _
    dsimp only [A]
    rw [tensor_add D M v v' hx, tensor_add D M v v' (D.tensor_smooth M u hx),
      tensor_vector_add D M u (D.tensor_smooth M v hx) (D.tensor_smooth M v' hx),
      add_sub_add_comm]
  · intro u v e b hu hv
    exact sub_eq_zero.mpr (tensor_tensor D M u v e b hu hv hx)

/-- The original magnetic field commutes with the stress tensor on every
smooth vector for spacelike separated supports. Neither test has to be compact. -/
theorem tensor_magnetic_separated (f : Window) (g : RealTest)
    (hs : ∀ i, Edge.Separated (f i) g) (hx : Smooth R x) :
    D.tensorField M f (Chain.magneticField h ha M (complexify g) x) =
      Chain.magneticField h ha M (complexify g) (D.tensorField M f x) := by
  refine commute_of_limits (A := D.tensorBlock M f)
    (l := 𝓝[≠] (0 : ℝ)) (m := 𝓝[≠] (0 : ℝ)) (spectrum R)
    ((Chain.magneticMatrix h ha M).controlled (complexify g))
    (fun ε => D.tensor_controlled M (cutWindow ε f))
    (fun δ => (Chain.magneticMatrix h ha M).controlled (complexify (cut δ g)))
    (fun _ hv => tensor_limit D M f hv) (fun _ hv => magnetic_limit h ha M g hv) hx ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact tensor_magnetic_compact D M (cutWindow ε f) (cut δ g)
    (fun i => (cut_support hε (f i)).1) (cut_support hδ g).1
    (fun i u hu v hv => hs i u ((cut_support hε (f i)).2 hu) v ((cut_support hδ g).2 hv)) hx

/-- Spacelike locality for arbitrary real tensor windows, testing separation
between every pair of components. -/
theorem tensor_tensor_separated (f g : Window)
    (hs : ∀ i j, Edge.Separated (f i) (g j)) (hx : Smooth R x) :
    D.tensorField M f (D.tensorField M g x) = D.tensorField M g (D.tensorField M f x) := by
  refine commute_of_limits (A := D.tensorBlock M f)
    (l := 𝓝[≠] (0 : ℝ)) (m := 𝓝[≠] (0 : ℝ)) (spectrum R)
    (D.tensor_controlled M g) (fun ε => D.tensor_controlled M (cutWindow ε f))
    (fun δ => D.tensor_controlled M (cutWindow δ g))
    (fun _ hv => tensor_limit D M f hv) (fun _ hv => tensor_limit D M g hv) hx ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact tensor_tensor_compact D M (cutWindow ε f) (cutWindow δ g)
    (fun i => (cut_support hε (f i)).1) (fun j => (cut_support hδ (g j)).1)
    (fun i j u hu v hv => hs i j u ((cut_support hε (f i)).2 hu)
      v ((cut_support hδ (g j)).2 hv)) hx

section Magnetic

variable (h : IsMagneticCFTLimit ν z μ R Δ) (ha : IsVanishingMesh a) (M : Unit.Model μ R p)

theorem magnetic_wedge (f g : RealTest) (e : Circle) (b : Point 2)
    (hf : Edge.Supported (Schur.region e b) f)
    (hg : Edge.Supported (Schur.opposite e b) g) (hx : Smooth R x) :
    Chain.magneticField h ha M (complexify f) (Chain.magneticField h ha M (complexify g) x) =
      Chain.magneticField h ha M (complexify g) (Chain.magneticField h ha M (complexify f) x) :=
  wedge h e b ((Chain.magneticMatrix h ha M).controlled (complexify f))
    ((Chain.magneticMatrix h ha M).controlled (complexify g))
    ((Chain.magneticMatrix_hermitian h ha M).smear
      (f := complexify f) (g := complexify f) (fun q => (Complex.conj_ofReal (f q)).symm))
    ((Chain.magneticMatrix_hermitian h ha M).smear
      (f := complexify g) (g := complexify g) (fun q => (Complex.conj_ofReal (g q)).symm))
    (Chain.magnetic_affiliated h ha M hf) (Chain.magnetic_affiliated h ha M hg) hx

theorem magnetic_compact (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (hs : Edge.Separated f g) (hx : Smooth R x) :
    Chain.magneticField h ha M (complexify f) (Chain.magneticField h ha M (complexify g) x) =
      Chain.magneticField h ha M (complexify g) (Chain.magneticField h ha M (complexify f) x) := by
  let A (u v : RealTest) :=
    Chain.magneticField h ha M (complexify u) (Chain.magneticField h ha M (complexify v) x) -
      Chain.magneticField h ha M (complexify v) (Chain.magneticField h ha M (complexify u) x)
  refine sub_eq_zero.mp (Separate.of_wedge A ?_ ?_ ?_ f g hf hg hs)
  · intro u u' v _ _ _
    dsimp only [A]
    rw [magnetic_add h ha M u u' (Chain.magneticField_smooth h ha M _ hx),
      magnetic_add h ha M u u' hx, magnetic_vector_add h ha M v
        (Chain.magneticField_smooth h ha M _ hx) (Chain.magneticField_smooth h ha M _ hx),
      add_sub_add_comm]
  · intro u v v' _ _ _
    dsimp only [A]
    rw [magnetic_add h ha M v v' hx,
      magnetic_add h ha M v v' (Chain.magneticField_smooth h ha M _ hx),
      magnetic_vector_add h ha M u
        (Chain.magneticField_smooth h ha M _ hx) (Chain.magneticField_smooth h ha M _ hx),
      add_sub_add_comm]
  · intro u v e b hu hv
    exact sub_eq_zero.mpr (magnetic_wedge h ha M u v e b hu hv hx)

theorem magnetic_separated (f g : RealTest) (hs : Edge.Separated f g) (hx : Smooth R x) :
    Chain.magneticField h ha M (complexify f) (Chain.magneticField h ha M (complexify g) x) =
      Chain.magneticField h ha M (complexify g) (Chain.magneticField h ha M (complexify f) x) := by
  refine commute_of_limits (A := (Chain.magneticMatrix h ha M).smear (complexify f))
    (l := 𝓝[≠] (0 : ℝ)) (m := 𝓝[≠] (0 : ℝ)) (spectrum R)
    ((Chain.magneticMatrix h ha M).controlled (complexify g))
    (fun ε => (Chain.magneticMatrix h ha M).controlled (complexify (cut ε f)))
    (fun δ => (Chain.magneticMatrix h ha M).controlled (complexify (cut δ g)))
    (fun _ hv => magnetic_limit h ha M f hv) (fun _ hv => magnetic_limit h ha M g hv) hx ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact magnetic_compact h ha M (cut ε f) (cut δ g) (cut_support hε f).1 (cut_support hδ g).1
    (fun u hu v hv => hs u ((cut_support hε f).2 hu) v ((cut_support hδ g).2 hv)) hx

end Magnetic

/-- A real tensor window with exactly one prescribed component. -/
def single (i j : Fin 3) (f : RealTest) : Window := fun a => if a = (i,j) then f else 0

theorem single_support (i j : Fin 3) (f : RealTest) (a : Index) :
    tsupport (⇑(single i j f a)) ⊆ tsupport (⇑f) := by
  by_cases h : a = (i,j)
  · simp [single, h]
  · rw [single, ite_eq_right h]
    exact closure_mono fun _ hx => (hx rfl).elim

theorem tensor_single (i j : Fin 3) (f : RealTest) (hx : Smooth R x) :
    D.tensorField M (single i j f) x = D.stress M i j (complexify f) x := by
  rw [D.tensor_apply M _ hx, Finset.sum_eq_single (i,j)]
  · change D.stress M i j (complexify (single i j f (i,j))) x = _
    rw [single, ite_eq_left rfl]
  · intro a _ ha
    change (D.matrix M a.1 a.2).field (complexify (single i j f a)) x = 0
    rw [single, ite_eq_right ha, map_zero, (D.matrix M a.1 a.2).test_zero hx]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem stress_magnetic_real (i j : Fin 3) (f g : RealTest)
    (hs : Edge.Separated f g) (hx : Smooth R x) :
    D.stress M i j (complexify f) (Chain.magneticField h ha M (complexify g) x) =
      Chain.magneticField h ha M (complexify g) (D.stress M i j (complexify f) x) := by
  have he := tensor_magnetic_separated D M (single i j f) g
    (fun a u hu => hs u (single_support i j f a hu)) hx
  rw [tensor_single D M i j f (Chain.magneticField_smooth h ha M _ hx),
    tensor_single D M i j f hx] at he
  exact he

theorem stress_stress_real (i j k l : Fin 3) (f g : RealTest)
    (hs : Edge.Separated f g) (hx : Smooth R x) :
    D.stress M i j (complexify f) (D.stress M k l (complexify g) x) =
      D.stress M k l (complexify g) (D.stress M i j (complexify f) x) := by
  have he := tensor_tensor_separated D M (single i j f) (single k l g)
    (fun a b u hu v hv => hs u (single_support i j f a hu) v (single_support k l g b hv)) hx
  rw [tensor_single D M k l g hx, tensor_single D M i j f hx,
    tensor_single D M i j f ((D.matrix M k l).smooth (complexify g) hx),
    tensor_single D M k l g ((D.matrix M i j).smooth (complexify f) hx)] at he
  exact he

/-- Every real-linear coordinate projection of a complex test shrinks
its topological support. -/
theorem part_support (L : ℂ →L[ℝ] ℝ) (f : 𝓢(Point 2, ℂ)) :
    tsupport (⇑(SchwartzMap.postcompCLM L f)) ⊆ tsupport (⇑f) := by
  refine closure_mono fun q hq hz => hq ?_
  change L (f q) = 0
  rw [hz, map_zero]

/-- Complexify one slot without changing the other test or the input vector. -/
theorem complex_left (P Q : PointMatrix R) (f g : 𝓢(Point 2, ℂ)) (hx : Smooth R x)
    (h : ∀ u : RealTest, tsupport (⇑u) ⊆ tsupport (⇑f) →
      P.field (complexify u) (Q.field g x) = Q.field g (P.field (complexify u) x)) :
    P.field f (Q.field g x) = Q.field g (P.field f x) := by
  let r : RealTest := SchwartzMap.postcompCLM Complex.reCLM f
  let s : RealTest := SchwartzMap.postcompCLM Complex.imCLM f
  have he : f = complexify r + Complex.I • complexify s := by
    ext q
    change f q = ((f q).re : ℂ) + Complex.I * ((f q).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  have hi : Smooth R (Complex.I • P.field (complexify s) x) :=
    (domain R).smul_mem Complex.I (P.smooth _ hx)
  rw [he, P.test_add _ _ (Q.smooth g hx), P.test_smul _ _ (Q.smooth g hx),
    P.test_add _ _ hx, P.test_smul _ _ hx,
    Q.field_add g (P.smooth (complexify r) hx) hi, Q.field_smul g _ (P.smooth (complexify s) hx),
    h r (part_support Complex.reCLM f), h s (part_support Complex.imCLM f)]

theorem complex_pair (P Q : PointMatrix R)
    (hr : ∀ u v : RealTest, Edge.Separated u v →
      P.field (complexify u) (Q.field (complexify v) x) =
        Q.field (complexify v) (P.field (complexify u) x))
    (f g : 𝓢(Point 2, ℂ))
    (hs : ∀ u ∈ tsupport (⇑f), ∀ v ∈ tsupport (⇑g), Minkowski.Spacelike (u-v))
    (hx : Smooth R x) : P.field f (Q.field g x) = Q.field g (P.field f x) := by
  refine complex_left P Q f g hx fun u hu => ?_
  symm
  refine complex_left Q P g (complexify u) hx fun v hv => ?_
  exact (hr u v (fun a ha b hb => hs a (hu ha) b (hv hb))).symm

theorem magnetic_magnetic (h : IsMagneticCFTLimit ν z μ R Δ) (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p) (f g : 𝓢(Point 2, ℂ))
    (hs : ∀ u ∈ tsupport (⇑f), ∀ v ∈ tsupport (⇑g), Minkowski.Spacelike (u-v))
    (hx : Smooth R x) :
    Chain.magneticField h ha M f (Chain.magneticField h ha M g x) =
      Chain.magneticField h ha M g (Chain.magneticField h ha M f x) :=
  complex_pair (Chain.magneticMatrix h ha M) (Chain.magneticMatrix h ha M)
    (fun u v huv => magnetic_separated h ha M u v huv hx) f g hs hx

theorem stress_magnetic (i j : Fin 3) (f g : 𝓢(Point 2, ℂ))
    (hs : ∀ u ∈ tsupport (⇑f), ∀ v ∈ tsupport (⇑g), Minkowski.Spacelike (u-v))
    (hx : Smooth R x) :
    D.stress M i j f (Chain.magneticField h ha M g x) =
      Chain.magneticField h ha M g (D.stress M i j f x) :=
  complex_pair (D.matrix M i j) (Chain.magneticMatrix h ha M)
    (fun u v huv => stress_magnetic_real D M i j u v huv hx) f g hs hx

theorem magnetic_stress (i j : Fin 3) (f g : 𝓢(Point 2, ℂ))
    (hs : ∀ u ∈ tsupport (⇑f), ∀ v ∈ tsupport (⇑g), Minkowski.Spacelike (u-v))
    (hx : Smooth R x) :
    Chain.magneticField h ha M f (D.stress M i j g x) =
      D.stress M i j g (Chain.magneticField h ha M f x) := by
  refine (stress_magnetic D M i j g f ?_ hx).symm
  intro v hv u hu
  obtain ⟨e,b,h₁,h₂⟩ := Separate.spacelike_iff.mp (hs u hu v hv)
  refine Separate.spacelike_of_wedge (e := -e) (b := b) ?_ ?_
  · rwa [← Separate.opposite_eq]
  · rwa [Separate.opposite_eq, neg_neg]

theorem stress_stress (i j k l : Fin 3) (f g : 𝓢(Point 2, ℂ))
    (hs : ∀ u ∈ tsupport (⇑f), ∀ v ∈ tsupport (⇑g), Minkowski.Spacelike (u-v))
    (hx : Smooth R x) :
    D.stress M i j f (D.stress M k l g x) = D.stress M k l g (D.stress M i j f x) :=
  complex_pair (D.matrix M i j) (D.matrix M k l)
    (fun u v huv => stress_stress_real D M i j k l u v huv hx) f g hs hx

end StressTensor.IsingIII.RealTime.Local
end
