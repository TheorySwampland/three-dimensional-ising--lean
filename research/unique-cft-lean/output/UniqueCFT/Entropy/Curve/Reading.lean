module

public import UniqueCFT.Entropy.Loop.Placement
public import UniqueCFT.Entropy.Contact.Sample
public import UniqueCFT.Entropy.Contact.Cut

/-! Physical curved cuts. The finite reading uses the same random
placement in all four entropies. Its proposed limit is an extended
nonnegative inclusion increment, without separate absolute entropies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra MeasureTheory Filter Set Metric
open Geometry (conditional planeReading planeReading_eq)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def reading (S : Finset Site → ℝ) (N : ℝ) (B U V : Set ℂ) :=
  conditional (planeReading S) (magnify N B) (magnify N U) (magnify N V)

def charge (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (B U V : Set ℂ) : ℝ≥0∞ :=
  chargeAt Ω (M B) (join (M B) (M U)) (M V)

def Transfers (S : Finset Site → ℝ) (N : ℕ → ℝ) (Ω : H)
    (M : Set ℂ → VonNeumannAlgebra H) (B U V : Set ℂ) : Prop :=
  charge Ω M B U V ≠ ⊤ ∧
    Tendsto (fun n => reading S (N n) B U V) atTop (𝓝 (charge Ω M B U V).toReal)

def sample (S : Finset Site → ℝ) (N : ℝ) (B U V : Set ℂ) (ω : Circle × ℂ) : ℝ :=
  cmi S (sites ω (magnify N U)) (sites ω (magnify N B)) (sites ω (magnify N V))

variable {S : Finset Site → ℝ} {B U V X Y : Set ℂ} {N : ℝ}

theorem scaled_disjoint (hN : 0 < N) (hd : Disjoint U V) :
    Disjoint (magnify N U) (magnify N V) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have h := congrArg (fun z : ℂ => N⁻¹ • z) he
  simp only [inv_smul_smul₀ hN.ne'] at h
  exact Set.disjoint_left.mp hd hx (h ▸ hy)

theorem sample_eq (S : Finset Site → ℝ) (hN : 0 < N)
    (hb : Window B) (hu : Window U) (hv : Window V) :
    Integrable (sample S N B U V) law ∧
      (∫ ω, sample S N B U V ω ∂law) = reading S N B U V := by
  have h₀ := hb.magnify hN
  have h₁ := hu.magnify hN
  have h₂ := hv.magnify hN
  have ha := integrable_sites S (h₀.union h₁)
  have hc := integrable_sites S (h₀.union h₂)
  have hd := integrable_sites S h₀
  have he := integrable_sites S ((h₀.union h₁).union h₂)
  rw [reading,conditional,planeReading_eq (h₀.union h₁),planeReading_eq (h₀.union h₂),
    planeReading_eq h₀,planeReading_eq ((h₀.union h₁).union h₂)]
  unfold average
  have hac : Integrable (fun ω => S (sites ω (magnify N B ∪ magnify N U)) +
      S (sites ω (magnify N B ∪ magnify N V))) law := ha.add hc
  have hacd : Integrable (fun ω => S (sites ω (magnify N B ∪ magnify N U)) +
      S (sites ω (magnify N B ∪ magnify N V)) - S (sites ω (magnify N B))) law := hac.sub hd
  rw [← integral_add ha hc,← integral_sub hac hd,← integral_sub hacd he]
  have hi := hacd.sub he
  unfold sample
  simp only [cmi,sites_union (h₀.union h₁).bounded h₂.bounded,
    sites_union h₀.bounded h₁.bounded,sites_union h₀.bounded h₂.bounded,
    Finset.union_comm (sites _ (magnify N U)) (sites _ (magnify N B))] at hi ⊢
  exact ⟨hi,trivial⟩

theorem sample_mono (h : Submodular S) (hN : 0 < N)
    (hx : Window X) (hy : Window Y) (hd : Disjoint X Y) (hu : U ⊆ X) (hv : V ⊆ Y)
    (B : Set ℂ) (ω : Circle × ℂ) : sample S N B U V ω ≤ sample S N B X Y ω :=
  h.cmi_mono (sites_mono (hx.magnify hN).bounded (image_mono hu) ω)
    (sites_mono (hy.magnify hN).bounded (image_mono hv) ω)
    (sites_disjoint (hx.magnify hN) (hy.magnify hN) (scaled_disjoint hN hd) ω)

theorem sample_nonneg (h : Submodular S) (hN : 0 < N) (hu : Window U) (hv : Window V)
    (hd : Disjoint U V) (B : Set ℂ) (ω : Circle × ℂ) : 0 ≤ sample S N B U V ω :=
  h.cmi_nonneg_of_disjoint (sites_disjoint (hu.magnify hN) (hv.magnify hN) (scaled_disjoint hN hd) ω)

theorem reading_nonneg (h : Submodular S) (hN : 0 < N)
    (hb : Window B) (hu : Window U) (hv : Window V) (hd : Disjoint U V) :
    0 ≤ reading S N B U V := by
  rw [← (sample_eq S hN hb hu hv).2]
  exact integral_nonneg (sample_nonneg h hN hu hv hd B)

theorem reading_symm (S : Finset Site → ℝ) (N : ℝ) (B U V : Set ℂ) :
    reading S N B U V = reading S N B V U := by
  simp only [reading,conditional,union_assoc,union_comm (magnify N V) (magnify N U)]
  rw [add_comm]

theorem reading_chain (S : Finset Site → ℝ) (N : ℝ) (B U V X : Set ℂ) :
    reading S N B (U ∪ X) V =
      reading S N B U V + reading S N (B ∪ U) X V := by
  simp only [reading,conditional,magnify,image_union,union_assoc]
  ring

theorem charge_arm (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r u v : ℝ) :
    charge Ω M (ball 0 r) (leftArm r u) (rightArm r v) = cutContact Ω M r 0 u v := by
  rw [cutContact,diskAt_zero,leftAt_zero,rightAt_zero]
  rfl

end UniqueCFT.Entropy.Sweep.Curve
end
