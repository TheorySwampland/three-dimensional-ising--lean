module

public import UniqueCFT.Lattice.Report.Protocol
import Mathlib.Tactic.Linarith

/-! Retain the actual signed probe when choosing the finite menu.
The auxiliary letters continue to provide the screening estimates.
Every slot uses exactly the same odd response on the probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open Filter QFTModel.Ising3D Response
open Annulus (core)
open Entropy (Pattern)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest}
    {r R V ε K : ℝ} {L : Functional}

structure Marker (P : Protocol ν p) where
  test : RealTest
  interior : tsupport ⇑test ⊆ Metric.closedBall 0 P.r
  value : ∀ (i : P.menu.I) (ω : TemperedField),
    (((P.menu.rule i).sensor.read ω).mean P.menu.mark) = profile (ω test)

theorem choose_bit (h : Magnetic ν L K) (p : NormalizationTest) (hr : 0 < r) :
    ∃ (f : RealTest) (G : Sensor Bool),
      tsupport ⇑f ⊆ Metric.closedBall 0 r ∧ (∀ ω, (G.read ω).mean score = profile (ω f)) ∧
      G.Regular r (1/4) ∧ (∀ ω b, (G.read (-ω)).mass (!b) = (G.read ω).mass b) ∧
      ∃ c > 0, ∃ δ > 0, ∀ᶠ a in 𝓝[>] (0 : ℝ), G.Supported ν p a (core r a) ∧
        ∀ R ≥ r, R ≤ 1 → ∀ {A : Type} [Fintype A],
          ∀ (F : Sensor A) (W : Pattern (core R a) → Law (A × Bool)),
          (microscopic ν (core R a)).mean (fun x =>
            ((F.together G).rule ν p a (core R a) x).distance (W x)) ≤ δ →
          c ≤ gain ν a * L (Response.output W (fun x => score x.2)) ∧
            gain ν a * L (Response.output W (fun x => score x.2)) ≤ K := by
  have hk := h.positive
  obtain ⟨f,hf,t,_,c,hc,he⟩ := exists_sensor ν p (half_pos hr) hk
  have hl := half_lt_self hr
  refine ⟨t • f, sensor f t,
    (tsupport_smul_subset_right (fun _ => t) ⇑f).trans
      ((window_support hf).2.trans (Metric.closedBall_subset_closedBall hl.le)),
    fun ω => by rw [sensor_mean,map_smul,smul_eq_mul],
    sensor_regular hf hl t,sensor_flip f t,c/2,half_pos hc,c/(2*K),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds zero_lt_one),he] with a ha ha' hw
  have hs := hw.1.mono (Annulus.core_mono ha hl.le)
  refine ⟨hs,?_⟩
  intro R hr' hR A _ F W hW
  have hm := h.calibrated ha ha' hR
  exact stable_together hm hk (Finset.Subset.refl _) (hs.mono (Annulus.core_mono ha hr'))
    (hw.2 R (hl.le.trans hr') _ hm).1 F W hW

private theorem choose_menu (hL : Magnetic ν L K) (p : NormalizationTest)
    (hr : 0 < r) (hR : r < R) (hv : R < V) (hV : V ≤ 1) (he : 0 < ε) :
    ∃ (M : Menu ν p L r R V ε K) (f : RealTest), tsupport ⇑f ⊆ Metric.closedBall 0 r ∧
      ∀ i ω, ((M.rule i).sensor.read ω).mean M.mark = profile (ω f) := by
  obtain ⟨t,ht,ht'⟩ := exists_between hv
  obtain ⟨T,hT,hT'⟩ := exists_between ht'
  obtain ⟨U,hU,hU'⟩ := exists_between hT'
  obtain ⟨C,hC,hsep⟩ := Annulus.exists_history_bound ν (((hr.trans hR).trans ht).trans hT) hU hU'
  have hc := zero_lt_one.trans_le hC
  let d := ε / (4 * C)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨P⟩ := exists_catalogue ν p hr hR ht hT hU.le (show 0 < d / 8 by positivity)
  obtain ⟨f,G,hf,hvalue,hg,hflip,c,hc',δ,hδ,hbit⟩ := choose_bit hL p hr
  let φ := fun z : P.A × Bool => (P.flip z.1,!z.2)
  have hφ : Function.Involutive φ := by
    rintro ⟨i,b⟩
    simp [φ,P.involutive i]
  let H := fun z : P.A × Bool => score z.2
  let m := P.floor * (1/4)
  have hm : 0 < m := mul_pos P.pos (by norm_num)
  have hreg (i : P.I) : ((P.sensor i).together G).Regular (P.radius i) m :=
    (P.regular i).together (hg.weaken (P.extent i).1 le_rfl) P.pos.le (by norm_num)
  have hsym (i : P.I) (ω : TemperedField) (b : P.A × Bool) :
      (((P.sensor i).together G).read (-ω)).mass (φ b) =
      (((P.sensor i).together G).read ω).mass b :=
    congrArg₂ (· * ·) (P.symmetric i ω b.1) (hflip ω b.2)
  choose Q hQ using fun i => Formula.exists_of_regular hφ (hreg i) (hsym i)
  let D := min δ (d * m / 4)
  have hlate : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i : P.I,
      RowBound ν p (P.radius i) T U (d/8) a (P.sensor i) →
        Responsive ν p L (P.radius i) V ε D c K a (Q i).sensor H := by
    filter_upwards [self_mem_nhdsWithin,hsep,hbit] with a ha hsep' hbit' i hi
    rw [hQ]
    have hi' := (P.extent i).2.trans (ht.le.trans hT.le)
    have hb := hi.together (by norm_num : (0 : ℝ) < 1/4) hg.lower
      (hbit'.1.mono (Annulus.core_mono ha (P.extent i).1))
    rw [show (2:ℝ) / (1/4) * (d/8) = d by ring] at hb
    exact ⟨hb.stable hc hm (hreg i).lower (mul_div_cancel₀ _ (by positivity)).le
      (min_le_right _ _) (fun v hv' => hsep' _ v hi' hv'), fun S hS =>
      hbit'.2 _ (P.extent i).1 ((P.extent i).2.trans (hv.le.trans hV))
        (P.sensor i) S (hS.trans (min_le_left _ _))⟩
  refine ⟨⟨P.I,P.A × Bool,φ,hφ,H,fun z => score_abs z.2,
    fun z => score_flip z.2,P.radius,P.extent,m,hm,D,by unfold D; positivity,
    c,hc',Q,?_,?_⟩,f,hf,?_⟩
  · intro μ hμ
    obtain ⟨i,hi⟩ := P.tangent μ hμ
    exact ⟨i,(hi.and (hlate.filter_mono inf_le_left)).mono fun _ h => h.2 i h.1⟩
  · filter_upwards [P.late,hlate] with a ha ha'
    obtain ⟨i,hi⟩ := ha
    exact ⟨i,ha' i hi⟩
  · intro i ω
    change ((Q i).sensor.read ω).mean H = _
    rw [hQ]
    exact (Law.pair_right ((P.sensor i).read ω) (G.read ω) score).trans (hvalue ω)

theorem exists_marker (ν : CriticalState) (p : NormalizationTest) :
    ∃ P : Protocol ν p, Nonempty (Marker P) := by
  obtain ⟨P⟩ := exists_protocol ν p
  obtain ⟨M,f,hf,h⟩ := choose_menu P.magnetic p P.positive P.width P.buffer
    (P.inside.le.trans (by norm_num)) (show 0 < Reach.rate / 196 by have := Reach.rate_pos; positivity)
  exact ⟨{ P with menu := M },⟨⟨f,hf,h⟩⟩⟩

end UniqueCFT.Report.Restart
end
