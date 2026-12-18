module

public import StressTensor.Local.Grid.Double.Slot

/-!
The pointwise limit of each marked moment exists on the full tuple
measure.  Its common Wick envelope is pulled back along mark erasure,
so walls between the two reports impose no new singularity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Double

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {s : ℕ → ℕ} {M : ℕ} {D : ℕ → Finset Site}
    {T : ∀ n, Finset ↥(D n)} {A B : Set (Point 2)}
    {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {W : WightmanFamily 2} {Δ : ℝ}

theorem branches (hT : StableAlong s (fun n => active (T n)) B) (R : ℝ) (k : ℕ) :
    ∀ᵐ x ∂tuple R k, ∀ᶠ n in atTop,
      (∀ i, (x i).1 = branch (s n) (T n) (x i)) ↔
        ∀ i, ((x i).1 = true ↔ (x i).2 ∈ B) := by
  have he : ∀ᵐ x ∂tuple R k, ∀ i, ∀ᶠ n in atTop,
      (grid (s n)).site (x i).2 ∈ active (T n) ↔ (x i).2 ∈ B := by
    apply eventually_all.mpr
    intro i
    have hp : MeasurePreserving Prod.snd (window R) (localVolume R) := measurePreserving_snd
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k => window R) (i := i)).eventually
      (hp.quasiMeasurePreserving.ae (ae_restrict_of_ae hT))
  filter_upwards [he] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn
  apply forall_congr'
  intro i
  unfold branch
  cases h : (x i).1 <;> simp [hn i]

variable (h : IsMagneticCFTLimit ν z μ W Δ) (hD : ∀ n, D n ⊆ Box (s n) M)
    (hs : Tendsto s atTop atTop) (hd : StableAlong s D A)
    (hT : StableAlong s (fun n => active (T n)) B) (k : ℕ)

include h hs hd

theorem unmarked_limit :
    ∃ Y : Config 2 k → ℝ, ∀ᵐ x ∂configurationVolume (M+1) k,
      Tendsto (fun n => tensor ν (s n) M (D n) x) atTop (𝓝 (Y x)) := by
  classical
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨η,hη,K,hK⟩ := comparison h p
  obtain ⟨A',hA⟩ := stable_box M
  have hA' : StableAlong id (fun n => Box n M) A' := hA
  have h₀ := ((hA'.comp hs).inter hd).tuple (M+1) k
  refine ⟨fun x => if ∀ i, x i ∈ A' ∩ A then Joint.probeScale μ p ^ k * K k x else 0,?_⟩
  filter_upwards [h₀,ae_distinct_coordinates (M+1) k] with x hx hi
  simp only [Function.comp_apply,id_eq] at hx
  have ht := (((ratio_limit h p).pow k).mul
    (tendsto_sampled_moment (ν := ν) hη hK grid k x hi)).comp hs
  split
  · next ha =>
      refine ht.congr' ?_
      filter_upwards [hx,hs.eventually (variance_pos ν p)] with n hn hp
      rw [tensor_eq ν _ _ _ p hp,ite_eq_left (hn.mpr ha)]
      rfl
  · next ha =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx,hs.eventually (variance_pos ν p)] with n hn hp
      rw [tensor_eq ν _ _ _ p hp,ite_eq_right (mt hn.mp ha)]

include hT

theorem marked_limit :
    ∃ Y : (Fin k → Marked) → ℝ, ∀ᵐ x ∂tuple (M+1) k,
      Tendsto (fun n => moment (hD n) ν (T n) x) atTop (𝓝 (Y x)) := by
  classical
  obtain ⟨Y,hY⟩ := unmarked_limit (M := M) h hs hd k
  refine ⟨fun x => if ∀ i, ((x i).1 = true ↔ (x i).2 ∈ B) then
    (Real.sqrt 2)^k * Y (forget x) else 0,?_⟩
  filter_upwards [(forget_preserving (M+1) k).quasiMeasurePreserving.ae hY,
    branches hT (M+1) k] with x hx hi
  split
  · next ha =>
      refine (hx.const_mul ((Real.sqrt 2)^k)).congr' ?_
      filter_upwards [hi] with n hn
      rw [moment_eq,ite_eq_left (hn.mpr ha)]
  · next ha =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hi] with n hn
      rw [moment_eq,ite_eq_right (mt hn.mp ha)]

theorem marked_distance {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => ∫ x, (moment (hD (a n)) ν (T (a n)) x -
      moment (hD (b n)) ν (T (b n)) x)^2 ∂tuple (M+1) k) atTop (𝓝 0) := by
  obtain ⟨Y,hY⟩ := marked_limit h hD hs hd hT k
  obtain ⟨g,hg,hg'⟩ := Grid.envelope h M k
  have hx := (forget_preserving (M+1) k).quasiMeasurePreserving.ae (ae_configuration (M+1) k)
  let G := fun x : Fin k → Marked => |(Real.sqrt 2)^k| * g (forget x)
  have hG : MemLp G 2 (tuple (M+1) k) :=
    (hg.comp_measurePreserving (forget_preserving (M+1) k)).const_mul _
  let F := fun n (x : Fin k → Marked) =>
    moment (hD (a n)) ν (T (a n)) x - moment (hD (b n)) ν (T (b n)) x
  have hu : ∀ᶠ n in atTop, ∀ x : Fin k → Marked, Function.Injective (forget x) →
      (∀ i, ‖forget x i‖ ≤ (M:ℝ)+1) → |F n x| ≤ G x + G x := by
    filter_upwards [(hs.comp ha).eventually hg',(hs.comp hb).eventually hg'] with n h₁ h₂
    intro x hi hi'
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (moment_le _ _ _ x).trans
        (mul_le_mul_of_nonneg_left (h₁ _ _ hi hi') (abs_nonneg _))
    exact (moment_le _ _ _ x).trans
      (mul_le_mul_of_nonneg_left (h₂ _ _ hi hi') (abs_nonneg _))
  have hlim : Tendsto (fun n => ∫ x, (F n x - (0:ℝ))^2 ∂tuple (M+1) k) atTop (𝓝 0) := by
    refine tendsto_sq_error_of_majorant (A := F) (Y := fun _ => 0)
      (fun n => ((moment_measurable (hD (a n)) ν _ k).sub
        (moment_measurable (hD (b n)) ν _ k)).aestronglyMeasurable) (hG.add hG) ?_ ?_ ?_
    · exact hx.mono fun x h' => hu.mono fun _ h'' => h'' x h'.1 h'.2
    · exact hu.mono fun _ h' => hx.mono fun x h'' => h' x h''.1 h''.2
    filter_upwards [hY] with x h'
    simpa only [F,sub_self,Function.comp_apply] using (h'.comp ha).sub (h'.comp hb)
  simpa only [F,sub_zero] using hlim

end StressTensor.Local.Grid.Double
