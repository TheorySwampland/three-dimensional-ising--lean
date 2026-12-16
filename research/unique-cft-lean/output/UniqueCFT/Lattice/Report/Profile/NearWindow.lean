module

public import UniqueCFT.Lattice.Report.Profile.NearSample
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Band
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mesoscopic displacement is much smaller than the distance
to the retained marks. Its exponent is selected after the fixed
seminorm of the moving insertion is known. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Rigidity.Profile Filter Set
open Rigidity.Profile.Short (Nodes Index gapGrid scale level zone active)

variable {Q p d m b : ℕ} {a H C T r K x : ℝ}

theorem window_cost (hd : p ≤ d) (ha : 0 < a) (ht : 1 ≤ T) (he : H = T^(d+1))
    (hx : 0 ≤ x) (hC : 0 ≤ C) (hr : 0 ≤ r) (hk : r ≤ K*T)
    (h : (a*H)^(Q+m+1)*x ≤ C*H^Q*r^p) :
    x ≤ C*K^p/a^(Q+m+1)/T^(d*m) := by
  have ht' := zero_lt_one.trans_le ht
  have hu : 0 < H := he.symm ▸ pow_pos ht' _
  have hp : T^(d*m)*T^p ≤ H^(m+1) := by
    rw [he,←pow_add,←pow_mul]
    exact pow_le_pow_right₀ ht (by rw [Nat.add_mul,Nat.mul_add]; omega)
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hu Q)
  apply le_of_mul_le_mul_right _ (pow_pos ht' p)
  calc
    _ = a^(Q+m+1) * H^Q * x * (T^(d*m)*T^p) := by ring
    _ ≤ a^(Q+m+1) * H^Q * x * H^(m+1) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (a*H)^(Q+m+1)*x := by rw [mul_pow,pow_add H,pow_add H,pow_one]; ring
    _ ≤ C*H^Q*r^p := h
    _ ≤ C*H^Q*(K*T)^p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hk _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup Z] {S : Set (Config ι)}

theorem near_window (i : ι) (hb : 2 ≤ b) (hS : IsCompact S)
    (hδ : S ⊆ (separation ι).region) (hd : p ≤ d)
    (g : ℕ → Nodes ι → Z) (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, ∀ z : Nodes ι, ∀ s : Arc.Far.Sample {j : ι // j ≠ i} 1 2,
        s.H = (b:ℝ)^n → s.u = placeGrid z (some i) →
        (∀ j, s.v j = placeGrid z (some j.val)) →
        s.R ^ (Q+m+1) * ‖g n z‖ ≤ C * ((b:ℝ)^n)^Q * (extent (gapGrid i z))^p) :
    ∃ r D : ℝ, 0 < r ∧ 0 ≤ D ∧ ∀ᶠ j : Short.Index ι in Short.zone b d S i r,
      ‖g (Short.level d j.1) j.2.2‖ ≤ D/(Short.scale b j)^(d*m) := by
  obtain ⟨a,r,ha,hr,hs⟩ := near_sample hS hδ i hb
  let K := 1+2*(b:ℝ)^d
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨r,C*K^p/a^(Q+m+1),hr,by positivity,?_⟩
  have ht : Tendsto (fun j : Short.Index ι => Short.level d j.1) (Short.zone b d S i r) atTop :=
    tendsto_atTop_mono (fun j : Short.Index ι => Nat.le_mul_of_pos_right j.1 (Nat.succ_pos d))
      Short.zone_level
  filter_upwards [ht.eventually hs,ht.eventually h,Short.zone_active] with j h₁ h₂ hj
  obtain ⟨s,hH,hR,hu,hv⟩ := h₁ _ hj.1 _ hj.2.1
  have hw := h₂ _ s hH hu hv
  rw [hR] at hw
  have hl : 1 ≤ Short.scale b j := one_le_pow₀ (base_one hb).le
  refine window_cost hd ha hl (Short.level_pow b d j.1)
    (norm_nonneg _) hC (extent_pos _).le ?_ hw
  rw [extent,realPoint_site hb (Short.level d j.1),norm_smul_of_nonneg
    (pow_nonneg (base_pos hb).le _),Short.site_gapGrid,show K = 1+2*(b:ℝ)^d from rfl,add_mul,one_mul]
  exact add_le_add hl hj.2.2.2

end UniqueCFT.Report.Profile
end
