module

public import StressTensor.IsingIII.RealTime.Candidate.Placement
public import QFTInfra.WightmanAxiom.CovariantTensor

/-! Single-tensor vacuum products on the original joint domain.
Every symmetry uses one and the same physical unitary on the scalar
word, the tensor and the vacuum. No spectral estimate is made on the
action of a tensor away from the vacuum. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Candidate

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.Foundation.Minkowski
open QFTInfra.WickRotationReconstruction
open Filter Matrix UniqueCFT.Radial
open scoped Topology InnerProductSpace ComplexConjugate

open QFTInfra.WightmanAxiom
open QFTInfra.WightmanAxiom.JointField (complexify TensorLabel)
open UniqueCFT.Tube (Boundary basis testDeriv)

variable {H Label : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} {J : JointField 2 H Label} {w : JointDistribution 2 Label}
    {σ : Label} {S : TensorLabel 2 Label} {U : H ≃ₗᵢ[ℂ] H}

def labels (σ : Label) (S : TensorLabel 2 Label) (n : ℕ) (i j : Fin 3) :
    Fin (n+1) → Label := Fin.snoc (fun _ : Fin n => σ) (S i j)

def observed (w : JointDistribution 2 Label) (σ : Label) (S : TensorLabel 2 Label)
    (n : ℕ) : Distribution (n+1) := fun i j => w (n+1) (labels σ S n i j)

/-- The part of joint covariance used below. All field-level conditions
refer to the specified components of the supplied joint field. -/
structure VacuumLaw (J : JointField 2 H Label) (σ : Label) (S : TensorLabel 2 Label) :
    Prop where
  conserved : J.ConservedTensor S
  translation : ∀ a : Point 2, ∃ U, J.Preserves U ∧ J.Translates U a σ ∧
    ∀ i j, J.Translates U a (S i j)
  lorentz : ∀ L, IsProperOrthochronous L → ∃ U, J.Preserves U ∧
    J.TransformsScalar U L σ ∧ J.TransformsTensor U L S

abbrev Window := SchwartzMap (Point 2) ℂ

def partialTest (i : Fin 3) (f : Window) : Window :=
  LineDeriv.lineDerivOp (Pi.single i 1 : Point 2) f

/-- The final letter is distinguished, with no ordering condition on
the real supports. -/
def Split (f : Fin n → Window) (g : Window) (u : Test 2 (n+1)) : Prop :=
  ∀ x, u x = (∏ k, f k (x k.castSucc)) * g (x (Fin.last n))

theorem CompactProduct.split {u : Test 2 (n+1)} (hu : CompactProduct u) :
    ∃ (f : Fin n → Window) (g : Window), Split f g u := by
  obtain ⟨φ, _, he⟩ := hu
  refine ⟨fun k => complexify (φ k.castSucc), complexify (φ (Fin.last n)), fun x => ?_⟩
  rw [he, Fin.prod_univ_castSucc]
  rfl

variable {f : Fin n → Window} {g : Window} {u v : Test 2 (n+1)}

theorem Split.derivative (hu : Split f g u) (i : Fin 3) :
    Split f (partialTest i g) (testDeriv (Fin.last n) i u) := by
  intro x
  let γ := fun t : ℝ => x + t • basis (Fin.last n) i
  let y := fun t : ℝ => x (Fin.last n) + t • axis i
  have hγ : HasDerivAt γ (basis (Fin.last n) i) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (basis (Fin.last n) i)).const_add x
  have hy : HasDerivAt y (axis i) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add (x (Fin.last n))
  have h₀ : γ 0 = x := by simp [γ]
  have hd := (u.hasFDerivAt (γ 0)).comp_hasDerivAt 0 hγ
  rw [h₀] at hd
  apply hd.unique
  let c := ∏ k, f k (x k.castSucc)
  have he : (u : Config 2 (n+1) → ℂ) ∘ γ = fun t => c * g (y t) := by
    funext t
    rw [Function.comp_apply, hu]
    simp [c, γ, basis, y, axis, Fin.castSucc_ne_last]
  rw [he]
  have hg := (g.hasFDerivAt (y 0)).comp_hasDerivAt 0 hy
  simpa only [Function.comp_def, y, zero_smul, add_zero] using! hg.const_mul c

def magnetic (J : JointField 2 H Label) (σ : Label) (f : Fin n → Window) :
    Module.End ℂ J.domain :=
  (List.ofFn fun k => J.act σ (f k)).prod

def coefficient (J : JointField 2 H Label) (σ : Label) (f : Fin n → Window) :
    J.domain →ₗ[ℂ] ℂ :=
  (innerSL ℂ J.vacuum.val).toLinearMap.comp (J.domain.subtype.comp (magnetic J σ f))

/-- Factor out the final tensor on the original common domain. -/
theorem Split.moment (hu : Split f g u) (hr : J.Represents w)
    (σ : Label) (S : TensorLabel 2 Label) (i j : Fin 3) :
    observed w σ S n i j u = coefficient J σ f (J.act (S i j) g J.vacuum) := by
  let t : Fin (n+1) → Window := Fin.snoc f g
  have ht : ∀ x, u x = ∏ k, t k (x k) := by
    intro x
    rw [hu, Fin.prod_univ_castSucc]
    simp only [t, Fin.snoc_last, Fin.snoc_castSucc]
  rw [observed, hr _ _ t _ ht, JointField.wordVector, JointField.vector, JointField.word,
    List.map_ofFn, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  simp only [Function.comp_apply, t, labels, Fin.snoc_last, Fin.snoc_castSucc]
  rfl

def restrictUnitary (hU : J.Preserves U) : Module.End ℂ J.domain where
  toFun ξ := ⟨U ξ.val, (hU.domain ξ.val).mpr ξ.property⟩
  map_add' ξ η := Subtype.ext (map_add U ξ.val η.val)
  map_smul' c ξ := Subtype.ext (map_smul U c ξ.val)

theorem magnetic_intertwine (hU : J.Preserves U) {g : Fin n → Window}
    (he : ∀ k, ∀ ξ η : J.domain, U ξ.val = η.val →
      U (J.act σ (f k) ξ).val = (J.act σ (g k) η).val) (ξ : J.domain) :
    restrictUnitary hU (magnetic J σ f ξ) = magnetic J σ g (restrictUnitary hU ξ) := by
  induction n generalizing ξ with
  | zero => simp [magnetic]
  | succ n ih =>
    have hc (f : Fin (n+1) → Window) (ξ : J.domain) :
        magnetic J σ f ξ = J.act σ (f 0) (magnetic J σ (fun k : Fin n => f k.succ) ξ) := by
      rw [magnetic, List.ofFn_succ, List.prod_cons]
      rfl
    rw [hc, hc, ← ih (fun k => he k.succ)]
    exact Subtype.ext (he 0 _ _ rfl)

theorem coefficient_intertwine (hU : J.Preserves U) {g : Fin n → Window}
    (he : ∀ k, ∀ ξ η : J.domain, U ξ.val = η.val →
      U (J.act σ (f k) ξ).val = (J.act σ (g k) η).val) (ξ : J.domain) :
    coefficient J σ f ξ = coefficient J σ g (restrictUnitary hU ξ) := by
  change ⟪J.vacuum.val, (magnetic J σ f ξ).val⟫_ℂ =
    ⟪J.vacuum.val, (magnetic J σ g (restrictUnitary hU ξ)).val⟫_ℂ
  rw [← magnetic_intertwine hU he]
  exact (show ⟪J.vacuum.val, U (magnetic J σ f ξ).val⟫_ℂ =
    ⟪J.vacuum.val, (magnetic J σ f ξ).val⟫_ℂ by
      simpa only [hU.vacuum] using U.inner_map_map J.vacuum.val (magnetic J σ f ξ).val).symm

/-- A fixed unitary implementing both translations on the joint domain. -/
theorem translated (hr : J.Represents w) {a : Point 2} (hU : J.Preserves U)
    (hσ : J.Translates U a σ) (hS : ∀ i j, J.Translates U a (S i j))
    (hu : CompactProduct u) (hv : ∀ x, v x = u (fun k => x k - a))
    (i j : Fin 3) : observed w σ S n i j u = observed w σ S n i j v := by
  obtain ⟨f,g,hx⟩ := hu.split
  let P (φ : Window) := φ.compSubConstCLM ℝ a
  have hy : Split (P ∘ f) (P g) v := by
    intro x
    rw [hv, hx]
    rfl
  have hm : restrictUnitary hU (J.act (S i j) g J.vacuum) =
      J.act (S i j) (P g) J.vacuum :=
    Subtype.ext (hS i j g (P g) (fun _ => rfl) _ _ hU.vacuum)
  rw [hx.moment hr σ S, hy.moment hr σ S,
    coefficient_intertwine hU (f := f) (g := P ∘ f) (σ := σ)
      (fun k => hσ (f k) (P (f k)) (fun _ => rfl)), hm]

/-- Only the real proper orthochronous action is used. -/
theorem transformed (hr : J.Represents w) {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsProperOrthochronous L) (hU : J.Preserves U)
    (hσ : J.TransformsScalar U L σ) (hS : J.TransformsTensor U L S)
    (hu : CompactProduct u) (hv : ∀ x, v x = u (fun k => metricAdjoint L *ᵥ x k))
    (i j : Fin 3) :
    observed w σ S n i j u = ∑ r, ∑ s, (liftMatrix L r i * liftMatrix L s j) *
      observed w σ S n r s v := by
  obtain ⟨f,g,hx⟩ := hu.split
  let P (φ : Window) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (lorentzInvCLEquiv (properMatrix L hL)) φ
  have hy : Split (P ∘ f) (P g) v := by
    intro x
    rw [hv, hx]
    rfl
  have hm : restrictUnitary hU (J.act (S i j) g J.vacuum) =
      ∑ r, ∑ s, (liftMatrix L r i * liftMatrix L s j) • J.act (S r s) (P g) J.vacuum := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact hS g (P g) (fun _ => rfl) _ _ hU.vacuum i j
  rw [hx.moment hr σ S, coefficient_intertwine hU (f := f) (g := P ∘ f) (σ := σ)
      (fun k => hσ (f k) (P (f k)) (fun _ => rfl)), hm]
  simp only [map_sum, map_smul, smul_eq_mul, hy.moment hr σ S]

theorem VacuumLaw.translates (h : VacuumLaw J σ S) (hr : J.Represents w) (n : ℕ) :
    Translates (observed w σ S n) := by
  intro a u v hu hv i j
  obtain ⟨U,hU,hσ,hS⟩ := h.translation (-a)
  exact translated hr hU hσ hS hu (by simpa only [sub_neg_eq_add] using hv) i j

theorem metric_sum {D : Submodule ℂ H} (A : Fin 3 → D)
    (he : (A 0).val = ∑ k : Fin 2, (A k.succ).val) :
    ∑ i, metric ℂ 2 i i • A i = 0 := by
  apply Subtype.ext
  rw [Fin.sum_univ_succ]
  simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_neg, Submodule.coe_zero,
    metric, diagonal_apply_eq, ite_true, Fin.succ_ne_zero, ite_false, neg_one_smul,
    one_smul, he, neg_add_cancel]

/-- The only analytic input consists of the compact boundary values for
the ordered lists with a final tensor label. All their weak tensor laws
follow from the fields on the given domain. -/
theorem VacuumLaw.lastLaw (h : VacuumLaw J σ S) (hr : J.Represents w)
    {W : Word (n+1)}
    (hB : ∀ i j, Boundary (W i j) (observed w σ S n i j)) :
    LastLaw W (observed w σ S n) := by
  refine ⟨hB, ?_, ?_, ?_, ?_⟩
  · intro u hu i j
    obtain ⟨f,g,hx⟩ := hu.split
    rw [hx.moment hr σ S, hx.moment hr σ S, h.conserved.symmetric i j]
  · intro u hu
    obtain ⟨f,g,hx⟩ := hu.split
    have he := metric_sum (fun i => J.act (S i i) g J.vacuum)
      (h.conserved.traceless g J.vacuum)
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero, hx.moment hr σ S] using
      congrArg (coefficient J σ f) he
  · intro u hu j
    obtain ⟨f,g,hx⟩ := hu.split
    have he := metric_sum (fun i => J.act (S i j) (partialTest i g) J.vacuum)
      (h.conserved.conserved j g J.vacuum)
    simpa only [Fintype.sum_unique, map_sum, map_smul, smul_eq_mul, map_zero,
      fun i => (hx.derivative i).moment hr σ S i j] using congrArg (coefficient J σ f) he
  · intro L hL u v hu hv i j
    obtain ⟨U,hU,hσ,hS⟩ := h.lorentz L hL
    exact transformed hr hL hU hσ hS hu hv i j

/-- The unphased tensor vacuum point and the same magnetic point vectors
as in the cut identity. Each exterior configuration may use any admissible
common complex translation in the absolute tube. -/
theorem VacuumLaw.reading (h : VacuumLaw J σ S) (hr : J.Represents w)
    {W : Word (n+1)} (hB : ∀ i j, Boundary (W i j) (observed w σ S n i j))
    (V : Config 2 n → H) (bS : Fin 3 → Fin 3 → H)
    (he : ∀ X : Config 2 n, StrictMono (fun k => -(X k 0)) → (∀ k, 2 < -(X k 0)) →
      ∃ a, place (wickRotate (-X)) a ∈ forwardTube 2 (n+1) ∧ ∀ i j,
        ⟪V (fun k => UniqueCFT.GNS.Spectrum.Wick.timeMirror.motion (X k) - axis 0), bS i j⟫_ℂ =
          W i j (place (wickRotate (-X)) a))
    (Y : Config 2 n) (hm : StrictMono (fun k => -(Y k 0))) (hp : ∀ k, 2 < -(Y k 0)) :
    ScalarAt (fun i j X => conj (phase i j) *
      ⟪V (fun k => UniqueCFT.GNS.Spectrum.Wick.timeMirror.motion (X k) - axis 0), bS i j⟫_ℂ) Y :=
  (h.lastLaw hr hB).reading (h.translates hr n)
    (F := fun i j X =>
      ⟪V (fun k => UniqueCFT.GNS.Spectrum.Wick.timeMirror.motion (X k) - axis 0), bS i j⟫_ℂ)
    hm (by norm_num : (0 : ℝ) ≤ 2) hp he

#check @StressTensor.IsingIII.RealTime.Candidate.labels
#check @StressTensor.IsingIII.RealTime.Candidate.observed
#check @StressTensor.IsingIII.RealTime.Candidate.VacuumLaw
#check @StressTensor.IsingIII.RealTime.Candidate.Window
#check @StressTensor.IsingIII.RealTime.Candidate.partialTest
#check @StressTensor.IsingIII.RealTime.Candidate.Split
#check @StressTensor.IsingIII.RealTime.Candidate.CompactProduct.split
#check @StressTensor.IsingIII.RealTime.Candidate.Split.derivative
#check @StressTensor.IsingIII.RealTime.Candidate.magnetic
#check @StressTensor.IsingIII.RealTime.Candidate.coefficient
#check @StressTensor.IsingIII.RealTime.Candidate.Split.moment
#check @StressTensor.IsingIII.RealTime.Candidate.restrictUnitary
#check @StressTensor.IsingIII.RealTime.Candidate.magnetic_intertwine
#check @StressTensor.IsingIII.RealTime.Candidate.coefficient_intertwine
#check @StressTensor.IsingIII.RealTime.Candidate.translated
#check @StressTensor.IsingIII.RealTime.Candidate.transformed
#check @StressTensor.IsingIII.RealTime.Candidate.VacuumLaw.translates
#check @StressTensor.IsingIII.RealTime.Candidate.metric_sum
#check @StressTensor.IsingIII.RealTime.Candidate.VacuumLaw.lastLaw
#check @StressTensor.IsingIII.RealTime.Candidate.VacuumLaw.reading

#print axioms StressTensor.IsingIII.RealTime.Candidate.labels
#print axioms StressTensor.IsingIII.RealTime.Candidate.observed
#print axioms StressTensor.IsingIII.RealTime.Candidate.VacuumLaw
#print axioms StressTensor.IsingIII.RealTime.Candidate.Window
#print axioms StressTensor.IsingIII.RealTime.Candidate.partialTest
#print axioms StressTensor.IsingIII.RealTime.Candidate.Split
#print axioms StressTensor.IsingIII.RealTime.Candidate.CompactProduct.split
#print axioms StressTensor.IsingIII.RealTime.Candidate.Split.derivative
#print axioms StressTensor.IsingIII.RealTime.Candidate.magnetic
#print axioms StressTensor.IsingIII.RealTime.Candidate.coefficient
#print axioms StressTensor.IsingIII.RealTime.Candidate.Split.moment
#print axioms StressTensor.IsingIII.RealTime.Candidate.restrictUnitary
#print axioms StressTensor.IsingIII.RealTime.Candidate.magnetic_intertwine
#print axioms StressTensor.IsingIII.RealTime.Candidate.coefficient_intertwine
#print axioms StressTensor.IsingIII.RealTime.Candidate.translated
#print axioms StressTensor.IsingIII.RealTime.Candidate.transformed
#print axioms StressTensor.IsingIII.RealTime.Candidate.VacuumLaw.translates
#print axioms StressTensor.IsingIII.RealTime.Candidate.metric_sum
#print axioms StressTensor.IsingIII.RealTime.Candidate.VacuumLaw.lastLaw
#print axioms StressTensor.IsingIII.RealTime.Candidate.VacuumLaw.reading

end StressTensor.IsingIII.RealTime.Candidate
end
