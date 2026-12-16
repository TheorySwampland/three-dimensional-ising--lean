module

public import UniqueCFT.Lattice.Report.Spatial.Bump
public import UniqueCFT.Lattice.Report.Restart.Selector

/-! Choose the odd magnetic response from a spatially invariant
bump. The even calibration bit can use any other invariant window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Action

open Filter QFTModel.Ising3D Response Restart Coupling
open Annulus (core)
open Entropy (Pattern)
open scoped Classical Topology

variable {G : Type} [Group G] [Fintype G] (D : Action G)
    {ν : CriticalState} {r K : ℝ} {L : Functional}

theorem even_invariant {f : RealTest} (hf : ∀ g, (D.motion g).rigid.pull f = f)
    (g : G) (X : TemperedField) (b : Bool) :
    ((evenSensor f).read ((D.motion g).rigid.sample X)).mass b = ((evenSensor f).read X).mass b := by
  change (evenLaw (fun _ => (D.motion g).rigid.sample X f)).mass b =
    (evenLaw (fun _ => X f)).mass b
  rw [Rigid.sample_apply,hf]

theorem choose_bit (h : Magnetic ν L K) (p : NormalizationTest) (hr : 0 < r) :
    ∃ (f : RealTest) (J : Sensor Bool),
      tsupport ⇑f ⊆ Metric.closedBall 0 r ∧ (∀ ω, (J.read ω).mean score = profile (ω f)) ∧
      J.Regular r (1/4) ∧ (∀ ω b, (J.read (-ω)).mass (!b) = (J.read ω).mass b) ∧
      (∀ g X b, (J.read ((D.motion g).rigid.sample X)).mass b = (J.read X).mass b) ∧
      ∃ c > 0, ∃ δ > 0, ∀ᶠ a in 𝓝[>] (0 : ℝ), J.Supported ν p a (core r a) ∧
        ∀ R ≥ r, R ≤ 1 → ∀ {A : Type} [Fintype A],
          ∀ (F : Sensor A) (W : Pattern (core R a) → Law (A × Bool)),
          (microscopic ν (core R a)).mean (fun x =>
            ((F.together J).rule ν p a (core R a) x).distance (W x)) ≤ δ →
          c ≤ gain ν a * L (Response.output W (fun x => score x.2)) ∧
            gain ν a * L (Response.output W (fun x => score x.2)) ≤ K := by
  have hk := h.positive
  obtain ⟨f,hf,hi⟩ := D.exists_unit (half_pos hr)
  obtain ⟨t,_,c,hc,he⟩ := positive_profile ν p (half_pos hr) hf hk
  have hl := half_lt_self hr
  refine ⟨t • f,sensor f t,
    (tsupport_smul_subset_right (fun _ => t) ⇑f).trans
      ((window_support hf).2.trans (Metric.closedBall_subset_closedBall hl.le)),
    fun ω => by rw [sensor_mean,map_smul,smul_eq_mul],
    sensor_regular hf hl t,sensor_flip f t,?_,c/2,half_pos hc,c/(2*K),by positivity,?_⟩
  · intro g X b
    change (Response.kernel t (fun _ => (D.motion g).rigid.sample X f)).mass b =
      (Response.kernel t (fun _ => X f)).mass b
    rw [Rigid.sample_apply,hi]
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds zero_lt_one),he] with a ha ha' hw
  have hs := (sensor_support ν p t (half_pos hr) ha hf).mono (Annulus.core_mono ha hl.le)
  refine ⟨hs,?_⟩
  intro R hr' hR A _ F W hW
  have hm := h.calibrated ha ha' hR
  exact stable_together hm hk (Finset.Subset.refl _) (hs.mono (Annulus.core_mono ha hr'))
    (by simp only [sensor_mean]; exact (hw R (hl.le.trans hr') _ hm).1) F W hW

end UniqueCFT.Report.Spatial.Action
end
