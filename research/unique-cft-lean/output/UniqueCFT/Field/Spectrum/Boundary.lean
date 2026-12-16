module

public import UniqueCFT.Field.Spectrum.Source

/-! Boundary vectors of arbitrary Schwartz tests inside the OS Hilbert
space. The norm of a difference is determined by four continuous
Wightman pairings, so a dense family of Fourier-Laplace matches suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction Filter
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

variable {d n m : ℕ} [NeZero d] {E : Euclidean d} {R : WightmanFamily d}
    {φ : Test d n} {ψ : Test d m} {x y : Hilbert E}

def Approaches (E : Euclidean d) (φ : Test d n) (x : Hilbert E) : Prop :=
  ∃ (p : ℕ → Test d n) (f : ℕ → Source d n),
    (∀ i, Matches (f i) (p i)) ∧ Tendsto p atTop (𝓝 φ) ∧
    Tendsto (fun i => source E (f i)) atTop (𝓝 x)

theorem Matches.approaches {f : Source d n} (hf : Matches f φ) (E : Euclidean d) :
    Approaches E φ (source E f) :=
  ⟨fun _ => φ, fun _ => f, fun _ => hf, tendsto_const_nhds, tendsto_const_nhds⟩

theorem continuous_pairing (R : WightmanFamily d) (n m : ℕ) :
    Continuous (fun p : Test d n × Test d m => R.W (n+m) (p.1.conjTensorProduct p.2)) :=
  (R.axioms.tempered _).comp (conjTensorProduct_continuous_closure (d := d) (n := n) (m := m))

variable (h : Pair E R)

include h in
theorem Pair.inner_source_tendsto {ι : Type*} {l : Filter ι}
    {p : ι → Test d n} {q : ι → Test d m} {f : ι → Source d n} {g : ι → Source d m}
    (hf : ∀ i, Matches (f i) (p i)) (hg : ∀ i, Matches (g i) (q i))
    (hp : Tendsto p l (𝓝 φ)) (hq : Tendsto q l (𝓝 ψ)) :
    Tendsto (fun i => ⟪source E (f i),source E (g i)⟫_ℂ) l
      (𝓝 (R.W (n+m) (φ.conjTensorProduct ψ))) := by
  refine (((continuous_pairing R n m).tendsto _).comp (hp.prodMk_nhds hq)).congr ?_
  exact fun i => (h.source_pairing (hf i) (hg i)).symm

include h in
theorem Pair.inner_approaches (hx : Approaches E φ x) (hy : Approaches E ψ y) :
    ⟪x,y⟫_ℂ = R.W (n+m) (φ.conjTensorProduct ψ) := by
  obtain ⟨p,f,hf,hp,hx⟩ := hx
  obtain ⟨q,g,hg,hq,hy⟩ := hy
  exact tendsto_nhds_unique (hx.inner hy) (h.inner_source_tendsto hf hg hp hq)

include h in
theorem Pair.approaches_exists (φ : Test d n) : ∃ x, Approaches E φ x := by
  obtain ⟨p,hp,hφ⟩ := mem_closure_iff_seq_limit.mp (matches_dense d n φ)
  change ∀ i, ∃ f, Matches f (p i) at hp
  choose f hf using hp
  have hc : CauchySeq (fun i => source E (f i)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have h₁ := hφ.comp (tendsto_fst (g := (atTop : Filter ℕ)))
    have h₂ := hφ.comp (tendsto_snd (f := (atTop : Filter ℕ)))
    have hf₁ : ∀ i : ℕ × ℕ, Matches ((f ∘ Prod.fst) i) ((p ∘ Prod.fst) i) := fun i => hf _
    have hf₂ : ∀ i : ℕ × ℕ, Matches ((f ∘ Prod.snd) i) ((p ∘ Prod.snd) i) := fun i => hf _
    have hs := ((h.inner_source_tendsto hf₁ hf₁ h₁ h₁).sub
      (h.inner_source_tendsto hf₂ hf₁ h₂ h₁)).sub ((h.inner_source_tendsto hf₁ hf₂ h₁ h₂).sub
      (h.inner_source_tendsto hf₂ hf₂ h₂ h₂))
    have ht := Real.continuous_sqrt.tendsto _ |>.comp ((Complex.continuous_re.tendsto _).comp hs)
    simp only [sub_self, Complex.zero_re, Real.sqrt_zero] at ht
    simp only [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right]
    exact ht
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x,p,f,hf,hφ,hx⟩

def Pair.boundary (φ : Test d n) : Hilbert E := (h.approaches_exists φ).choose

theorem Pair.boundary_spec (φ : Test d n) : Approaches E φ (h.boundary φ) :=
  (h.approaches_exists φ).choose_spec

theorem Pair.inner_boundary (φ : Test d n) (ψ : Test d m) :
    ⟪h.boundary φ,h.boundary ψ⟫_ℂ = R.W (n+m) (φ.conjTensorProduct ψ) :=
  h.inner_approaches (h.boundary_spec φ) (h.boundary_spec ψ)

theorem Pair.boundary_eq_source {f : Source d n} (hf : Matches f φ) :
    h.boundary φ = source E f := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h.inner_boundary,
    h.inner_approaches (h.boundary_spec φ) (hf.approaches E),
    h.inner_approaches (hf.approaches E) (h.boundary_spec φ), h.source_pairing hf hf]
  simp

theorem Pair.boundary_add (φ ψ : Test d n) :
    h.boundary (φ + ψ) = h.boundary φ + h.boundary ψ := by
  have h₁ (χ : Test d n) :
      ⟪h.boundary χ, h.boundary (φ+ψ) - (h.boundary φ + h.boundary ψ)⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_add_right, h.inner_boundary, h.inner_boundary, h.inner_boundary,
      SchwartzMap.conjTensorProduct_add_right, (R.axioms.linear _).map_add, sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_add_left, h₁, h₁, h₁, add_zero, sub_self]

theorem Pair.boundary_smul (z : ℂ) (φ : Test d n) :
    h.boundary (z • φ) = z • h.boundary φ := by
  have h₁ (χ : Test d n) :
      ⟪h.boundary χ, h.boundary (z • φ) - z • h.boundary φ⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, h.inner_boundary, h.inner_boundary,
      SchwartzMap.conjTensorProduct_smul_right, (R.axioms.linear _).map_smul,
      smul_eq_mul, sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_smul_left, h₁, h₁, mul_zero, sub_self]

theorem Pair.boundary_continuous : Continuous (h.boundary (n := n)) := by
  apply continuous_iff_continuousAt.mpr
  intro φ
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hp : Continuous fun ψ : Test d n => ‖h.boundary ψ - h.boundary φ‖ := by
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right, h.inner_boundary]
    have c : Continuous fun p : Test d n × Test d n => R.W (n+n) (p.1.conjTensorProduct p.2) :=
      continuous_pairing R n n
    exact Real.continuous_sqrt.comp (Complex.continuous_re.comp
      (((c.comp (continuous_id.prodMk continuous_id)).sub
        (c.comp (continuous_const.prodMk continuous_id))).sub
        ((c.comp (continuous_id.prodMk continuous_const)).sub continuous_const)))
  simpa only [sub_self, norm_zero] using hp.tendsto φ

def Pair.boundaryMap (n : ℕ) : Test d n →L[ℂ] Hilbert E where
  toFun := h.boundary
  map_add' := h.boundary_add
  map_smul' := h.boundary_smul
  cont := h.boundary_continuous

end UniqueCFT.GNS.Spectrum.Wick
end
