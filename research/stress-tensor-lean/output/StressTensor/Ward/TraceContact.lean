module

public import StressTensor.Ward.Response
public import StressTensor.Bump.Uniform.Smear
public import StressTensor.Trace

/-! Recover the zero-gain displacement convention and its local trace
contact from the same insertion. The Ward law and the unprojected
zero-gain law are equivalent on the full symmetric test space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {H G : Point 2 → Tensor} {S : Reading} {m : ℕ} {f : Fin m → RealTest}

theorem compact_trace (hH : IsTensorTest H) :
    HasCompactSupport (fun x => (H x).trace) := by
  apply HasCompactSupport.of_support_subset_isCompact hH.1
  intro x hx
  by_contra h
  exact hx (by simp only [image_eq_zero_of_notMem_tsupport h, Matrix.trace_zero])

open scoped ContDiff in
theorem smooth_trace (hH : IsTensorTest H) : ContDiff ℝ ∞ (fun x => (H x).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact ContDiff.sum fun k _ => hH.2.2 k k

open Classical in
def traceTest (H : Point 2 → Tensor) : RealTest :=
  if h : IsTensorTest H then (compact_trace h).toSchwartzMap (smooth_trace h) else 0

theorem traceTest_apply (hH : IsTensorTest H) (x : Point 2) :
    traceTest H x = (H x).trace := by
  rw [traceTest,dite_eq_left hH]
  rfl

theorem traceTest_sub (hH : IsTensorTest H) (hG : IsTensorTest G) (c : ℝ) :
    traceTest (fun x => H x - c • G x) = traceTest H - c • traceTest G := by
  ext x
  simp only [traceTest_apply (Mollifier.test_sub hH hG c), Matrix.trace_sub, Matrix.trace_smul,
    sub_apply,smul_apply,traceTest_apply hH,traceTest_apply hG]

private theorem contact_apply (ρ ψ : RealTest) (x : Point 2) :
    SchwartzMap.smulLeftCLM ℝ ρ ψ x = ρ x * ψ x :=
  SchwartzMap.smulLeftCLM_apply_apply ρ.hasTemperateGrowth ψ x

theorem contact_sub (hi : UniqueCFT.IntegrableFieldProducts μ) (ρ τ : RealTest) (c : ℝ)
    (f : Fin m → RealTest) :
    contact μ (ρ - c • τ) f = contact μ ρ f - c * contact μ τ f := by
  rw [contact,contact,contact,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : SchwartzMap.smulLeftCLM ℝ (ρ - c • τ) (f i) =
      SchwartzMap.smulLeftCLM ℝ ρ (f i) + (-c) • SchwartzMap.smulLeftCLM ℝ τ (f i) := by
    ext x
    simp only [contact_apply,sub_apply,add_apply,
      smul_apply,smul_eq_mul]
    ring
  rw [he,moment_update_add_smul hi,neg_mul,sub_eq_add_neg]

theorem smear_linear (hT : HasSmearedLimit ν z ℓ T) : IsLinearReading T.smeared := by
  intro m f hf H G hH hG c
  have ht := (hT m f hf H hH).sub ((hT m f hf G hG).const_mul c)
  refine tendsto_nhds_unique (hT m f hf _ (Mollifier.test_sub hH hG c)) (ht.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (Bump.Uniform.lattice_linear ν z ℓ ha hf H G hH hG c).symm

/-- The contact is subtracted with coefficient Δ/3 per trace. -/
def zeroGain (μ : FieldLaw) (Δ : ℝ) (T : StressInsertion) : Reading :=
  fun m H f => T.smeared m H f - Δ/3 * contact μ (traceTest H) f

theorem zeroGain_linear (hi : UniqueCFT.IntegrableFieldProducts μ)
    (hT : HasSmearedLimit ν z ℓ T) : IsLinearReading (zeroGain μ Δ T) := by
  intro m f hf H G hH hG c
  rw [zeroGain,zeroGain,zeroGain,traceTest_sub hH hG,contact_sub hi,
    smear_linear hT m f hf H G hH hG c]
  ring

theorem zeroGain_trace (hT : HasSmearedLimit ν z ℓ T) :
    IsTraceContact μ Δ (zeroGain μ Δ T) := by
  intro m f hf ρ hρ
  have he : traceTest (fun x => ρ x • (1:Tensor)) = (3:ℝ) • ρ := by
    ext x
    rw [traceTest_apply (scalar_test ρ hρ),Matrix.trace_smul,Matrix.trace_one,
      Fintype.card_fin,smul_apply]
    norm_num [smul_eq_mul,mul_comm]
  have hc : contact μ ((3:ℝ) • ρ) f = 3 * contact μ ρ f := by
    rw [contact,contact,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he' : SchwartzMap.smulLeftCLM ℝ ((3:ℝ) • ρ) (f i) =
        (3:ℝ) • SchwartzMap.smulLeftCLM ℝ ρ (f i) := by
      ext x
      simp only [contact_apply,smul_apply,smul_eq_mul,mul_assoc]
    rw [he',moment_update_smul]
  rw [zeroGain,traceless_with_contacts hT m f hf ρ hρ,he,hc]
  ring

theorem zeroGain_zero (hH : IsTensorTest H) (htr : ∀ x, (H x).trace = 0) :
    zeroGain μ Δ T m H f = T.smeared m H f := by
  have he : traceTest H = 0 := by ext x; rw [traceTest_apply hH,htr];rfl
  have hc : contact μ 0 f = 0 := by
    unfold contact
    refine Finset.sum_eq_zero fun i _ => ?_
    have hg : SchwartzMap.smulLeftCLM ℝ (0:RealTest) (f i) = (0:ℝ) • (f i) := by
      ext x
      rw [contact_apply]
      simp
    rw [hg,moment_update_smul,zero_mul]
  rw [zeroGain,he,hc,mul_zero,sub_zero]

theorem zeroGain_project (hT : HasSmearedLimit ν z ℓ T) :
    IsProjection (zeroGain μ Δ T) T := by
  intro m f hf H hH
  rw [zeroGain_zero (project_test hH) (project_trace H)]
  exact tendsto_nhds_unique (hT m f hf H hH)
    ((hT m f hf _ (project_test hH)).congr fun a => smear_traceless_part ν z ℓ a H f)

theorem zeroGain_translation (hi : UniqueCFT.IntegrableFieldProducts μ)
    (hw : HasWardIdentity μ Δ T) : IsTranslation μ (zeroGain μ Δ T) := by
  intro m f hf v hv
  have he : traceTest (strain v) = divergence v := by
    ext x
    rw [traceTest_apply (strain_test hv),trace_strain]
  have hr : T.smeared m (strain v) f = response μ Δ v f := hw m f hf v hv
  rw [zeroGain,hr,he,response_gain hi Δ]
  ring

theorem ward_iff_translation (h : IsMagneticCFTLimit ν z μ R Δ)
    (hT : HasSmearedLimit ν z ℓ T) :
    HasWardIdentity μ Δ T ↔ IsTranslation μ (zeroGain μ Δ T) :=
  ⟨zeroGain_translation (integrable_products h.1),fun ht =>
    ward_of_projection h (zeroGain_linear (integrable_products h.1) hT)
      ht (zeroGain_trace hT) (zeroGain_project hT)⟩

theorem traceTest_support (hH : IsTensorTest H) :
    HasCompactSupport (traceTest H : Point 2 → ℝ) := by
  rw [show (traceTest H : Point 2 → ℝ) = fun x => (H x).trace from funext (traceTest_apply hH)]
  exact compact_trace hH

/-- Within the linear zero-gain convention, the projection and the local
trace determine the reading on each tested matrix without ambiguity. -/
theorem recover_zeroGain (hl : IsLinearReading S) (hc : IsTraceContact μ Δ S)
    (hp : IsProjection S T) (hf : IsCompactFamily f) (hH : IsTensorTest H) :
    S m H f = zeroGain μ Δ T m H f := by
  have ht := traceTest_support hH
  have he : project H = fun x => H x - (1/3:ℝ) • (traceTest H x • (1:Tensor)) := by
    funext x
    rw [project,traceTest_apply hH,smul_smul,one_div,inv_mul_eq_div]
  rw [zeroGain,hp m f hf H hH,he,hl m f hf H _ hH (scalar_test _ ht),
    hc m f hf _ ht]
  ring

theorem zeroGain_limit (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hT : HasSmearedLimit ν z ℓ T) (hf : IsCompactFamily f) (hH : IsTensorTest H) :
    Tendsto (fun a => smearedMoment ν z ℓ a H f -
      Δ/3 * contact (rescaledFieldLaw ν a (z a)) (traceTest H) f)
      (𝓝[>] 0) (𝓝 (zeroGain μ Δ T m H f)) :=
  (hT m f hf H hH).sub ((tendsto_contact hl (traceTest H) f).const_mul (Δ/3))

/-- Both amplitude conventions are realized by the same lattice limit.
This uses arbitrary overlapping magnetic tests in the trace contact. -/
theorem trace_convention (h : IsMagneticCFTLimit ν z μ R Δ)
    (o : Contact.Origin ν) {l ω δ τ θ : ℝ} (hr : Unit.Regime l ω δ τ)
    (hm : Contact.Margin o ω δ θ) (hc : Contact.CoarseAgreement ν z ℓ ω)
    (hT : HasSmearedLimit ν z ℓ T) :
    IsLinearReading (zeroGain μ Δ T) ∧ IsTranslation μ (zeroGain μ Δ T) ∧
      IsTraceContact μ Δ (zeroGain μ Δ T) ∧ IsProjection (zeroGain μ Δ T) T ∧
      HasTracelessLimit ν z ℓ (zeroGain μ Δ T) := by
  refine ⟨zeroGain_linear (integrable_products h.1) hT,
    (ward_iff_translation h hT).mp (ward h o hr hm hc hT),zeroGain_trace hT,
    zeroGain_project hT,?_⟩
  intro m f hf H hH ht
  rw [zeroGain_zero hH ht]
  exact hT m f hf H hH

end StressTensor.Ward
end
