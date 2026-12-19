module

public import StressTensor.IsingIII.RealTime.Chain.Polynomial
public import StressTensor.IsingIII.RealTime.Word.Multilinear
public import UniqueCFT.Conformal.Domain.WordTensor

/-! At the real boundary the magnetic tube function gives the original
Wightman family on every product of complex Schwartz tests. Real words
are identified as vectors before complex multilinearity is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open Function (update)
open scoped Topology SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) {p : NormalizationTest} (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p)
    {n : ℕ}

theorem magnetic_vector_zero (f : Fin n → RealTest) :
    Word.vector (fun _ => magneticMatrix h ha M) (fun i => complexify (f i)) 0 =
      GNS.vector R (List.ofFn f) := by
  induction n with
  | zero =>
    rw [List.ofFn_zero]
    rfl
  | succ n ih =>
    rw [Word.vector_succ, Pi.zero_apply, Tube.Z_zero]
    change magneticField h ha M (complexify (f 0))
      (Word.vector (fun _ => magneticMatrix h ha M) (fun i => complexify (Fin.tail f i)) 0) = _
    rw [ih, magnetic_word, List.ofFn_succ]
    rfl

theorem magnetic_scalar_real (f : Fin n → RealTest) :
    Word.scalar (fun _ => magneticMatrix h ha M) (fun i => complexify (f i)) 0 =
      R.W n (SchwartzMap.productTensor (fun i => complexify (f i))) := by
  rw [Word.scalar, magnetic_vector_zero]
  apply GNS.vacuum_moment R f
  intro x
  rw [SchwartzMap.productTensor_apply]
  rfl

/-- Extend an identity in all slots by complex multilinearity, replacing
only one letter at a time. -/
theorem ext_real_tests (F G : (Fin n → 𝓢(Point 2, ℂ)) → ℂ)
    (hF : ∀ f i g k, F (update f i (g + Complex.I • k)) =
      F (update f i g) + Complex.I • F (update f i k))
    (hG : ∀ f i g k, G (update f i (g + Complex.I • k)) =
      G (update f i g) + Complex.I • G (update f i k))
    (he : ∀ f : Fin n → RealTest, F (fun i => complexify (f i)) =
      G (fun i => complexify (f i))) (f : Fin n → 𝓢(Point 2, ℂ)) : F f = G f := by
  have hm (s : Finset (Fin n)) (u : Fin n → 𝓢(Point 2, ℂ))
      (hu : ∀ j, j ∉ s → ∃ v : RealTest, u j = complexify v) : F u = G u := by
    induction s using Finset.induction_on generalizing u with
    | empty =>
      choose v hv using fun j => hu j (Finset.notMem_empty _)
      rw [show u = fun i => complexify (v i) from funext hv, he]
    | @insert i s hi ih =>
      have hr (v : RealTest) : F (update u i (complexify v)) = G (update u i (complexify v)) := by
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j
          exact ⟨v, Function.update_self ..⟩
        rw [Function.update_of_ne hji]
        exact hu j (by simp only [Finset.mem_insert, hji, hj, or_self, not_false_eq_true])
      let g : RealTest := SchwartzMap.postcompCLM Complex.reCLM (u i)
      let k : RealTest := SchwartzMap.postcompCLM Complex.imCLM (u i)
      have hd : u i = complexify g + Complex.I • complexify k := by
        ext x
        change u i x = ((u i x).re : ℂ) + Complex.I * ((u i x).im : ℂ)
        rw [mul_comm, Complex.re_add_im]
      have hu' : update u i (complexify g + Complex.I • complexify k) = u := by
        rw [← hd, Function.update_eq_self]
      have ha := hF u i (complexify g) (complexify k)
      rw [hr, hr, ← hG, hu'] at ha
      exact ha
  exact hm Finset.univ f (fun j hj => (hj (Finset.mem_univ _)).elim)

/-- Exact recovery of the specified complex Wightman distribution on
the product tests, with no support or ordering hypothesis. -/
theorem magnetic_scalar_zero (f : Fin n → 𝓢(Point 2, ℂ)) :
    Word.scalar (fun _ => magneticMatrix h ha M) f 0 = R.W n (SchwartzMap.productTensor f) := by
  let P : Fin n → PointMatrix R := fun _ => magneticMatrix h ha M
  have hz : ∀ i : Fin n, (0 : Fin n → Tube.PointC) i ∈ Tube.closed := fun _ => Tube.closed_zero
  refine ext_real_tests (fun u => Word.scalar P u 0)
    (fun u => R.W n (SchwartzMap.productTensor u)) ?_ ?_ (magnetic_scalar_real h ha M) f
  · intro u i g k
    simp only [Word.scalar, Word.vector_add P 0 hz, Word.vector_smul P 0 hz,
      inner_add_right, inner_smul_right, smul_eq_mul]
  · intro u i g k
    rw [SchwartzMap.productTensor_update_add, SchwartzMap.productTensor_update_smul,
      (R.axioms.linear _).map_add, (R.axioms.linear _).map_smul]

theorem magnetic_boundary_zero {ι : Type*} {l : Filter ι}
    {u : ι → Fin n → 𝓢(Point 2, ℂ)} {f : Fin n → 𝓢(Point 2, ℂ)}
    {w : ι → Fin n → Tube.PointC} (hu : Tendsto u l (𝓝 f))
    (hw : Tendsto w l (𝓝 0)) (hc : ∀ᶠ t in l, ∀ i, w t i ∈ Tube.closed) :
    Tendsto (fun t => Word.scalar (fun _ => magneticMatrix h ha M) (u t) (w t)) l
      (𝓝 (R.W n (SchwartzMap.productTensor f))) := by
  rw [← magnetic_scalar_zero h ha M f]
  exact Word.joint_scalar _ (fun _ => Tube.closed_zero) hu hw hc

end StressTensor.IsingIII.RealTime.Chain
end
