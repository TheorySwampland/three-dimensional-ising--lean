module

public import StressTensor.Cone.Loading
public import StressTensor.Cone.Transfer
import StressTensor.Color.Local
import StressTensor.ParityBridge.Invariant

/-! A regularized pair with an observable limit meets the conditions
for insertion in the cone. Only uniqueness of the limiting reading
along subsequences is used to transport it by a change of variables. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory UniqueCFT.Radial UniqueCFT.Transfer StressTensor.Orbit
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {r : Realization ν p a μ} {Δ R t : ℝ} {seed : Seed} {f : Point 2 → ℝ}
    {d : Fin 4} {J : TemperedField → ℝ}

private theorem limit_invariant {g : TemperedField → TemperedField}
    (hg : MeasurePreserving g μ.toMeasure μ.toMeasure) {v : ℕ → TemperedField → ℝ}
    (he : ∀ i, ∀ᵐ ω ∂μ.toMeasure, v i (g ω) = v i ω)
    (h : TendstoInMeasure μ.toMeasure v atTop J) : ∀ᵐ ω ∂μ.toMeasure, J (g ω) = J ω := by
  obtain ⟨i,_,hi⟩ := h.exists_seq_tendsto_ae
  filter_upwards [hi,hg.quasiMeasurePreserving.ae hi,ae_all_iff.mpr he] with ω hω hk hu
  exact tendsto_nhds_unique (hk.congr fun n => hu (i n)) hω

theorem Mollifies.invariant (hj : Mollifies μ seed d R f J)
    (hμ : IsSubsequentialScalingLimit ν p a μ) : Invariant μ J := by
  let s n := (1/2:ℝ)^n
  have hs (n : ℕ) : 0 < s n := pow_pos (by norm_num) _
  have hl := hj s hs (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h i := smoothSum_invariant μ seed (s i) (hs i) d R f
  exact ⟨limit_invariant (neg_preserving hμ) (fun i => (h i).flip) hl,
    limit_invariant ((mirror (axis 0)).preserving hμ) (fun i => (h i).first) hl,
    limit_invariant ((mirror (axis 1)).preserving hμ) (fun i => (h i).second) hl⟩

theorem Mollifies.stable (hj : Mollifies μ seed d R f J) (hw : Window d R f)
    (hl : Loading r seed) (hs : IsScaleCovariant μ Δ) : Stable r Δ J := by
  intro g hg
  obtain ⟨d',R',f',k,hw',hk,hk'⟩ := hw.change hg
  obtain ⟨K,hK,hK'⟩ := hl hw'
  refine hK.congr ?_
  let s n := (1/2:ℝ)^n
  have hp (n : ℕ) : 0 < s n := pow_pos (by norm_num) _
  have ht : Tendsto s atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht' : Tendsto (fun i => k * s i) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul k
  obtain ⟨i,hi,hu⟩ := (hj s hp ht).exists_seq_tendsto_ae
  obtain ⟨j,hj',hv⟩ := ((hK' _ (fun n => mul_pos hk (hp n)) ht').comp
    hi.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hv,(hg.preserving r hs).quasiMeasurePreserving.ae hu] with ω hvω huω
  refine tendsto_nhds_unique hvω ((huω.comp hj'.tendsto_atTop).congr fun n => ?_)
  exact congrFun (hk' seed (s (i (j n))) (hp _)) ω

theorem Mollifies.middle (hj : Mollifies μ seed d R f J) (hw : Window d R f)
    (hl : Loading r seed) (hs : IsScaleCovariant μ Δ)
    (hf : tsupport f ⊆ outside (Real.exp (-t)) ∩ inside 1) :
    Middle r Δ t J := by
  have h := hw.limit_annulus hf hj
  exact ⟨hj.stable hw hl hs,hj.invariant r.limit,h.1,h.2⟩

theorem Middle.prod {ι : Type*} {F : ι → TemperedField → ℝ}
    (S : Finset ι) (hF : ∀ i ∈ S, Middle r Δ t (F i)) :
    Middle r Δ t (fun ω => ∏ i ∈ S, F i ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Middle.one r Δ t
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

end StressTensor.Cone
end
