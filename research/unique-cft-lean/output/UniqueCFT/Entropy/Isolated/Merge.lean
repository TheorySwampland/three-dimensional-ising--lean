module

public import UniqueCFT.Entropy.WordVacuum
public import UniqueCFT.Entropy.WordProduct
import Mathlib.Tactic.Linarith

/-! Deleting one color at a single merge. The left mark is removed
first, so the right mark sees the whole left history on the exterior.
The inclusion chain is split at the left relative commutant. Only the
right arm needs to be an admissible spatial test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {D L R X Y : VonNeumannAlgebra H}

theorem delete_left (v : Vacuum Ω) (hx : Factor X) (hl : X ≤ L)
    (hd : Apart D L) (hr : Apart D R) (ha : Apart L R) (ht : Approximable R) :
    change Ω X (cap (join D R) L) (cap D L) ≤
      chargeAt Ω (join D (meet L X.commutant)) (join D L) R := by
  let E := meet L X.commutant
  have he : E ≤ L := (le_meet.mp le_rfl).1
  have hs : Apart E X := (le_meet.mp le_rfl).2
  have hi := FiniteChain.info_le v.finite v.unit (adjoins Ω) ht
    (hr.join_left (ha.mono he le_rfl)).symm (ha.symm.mono le_rfl hl)
    ((hd.mono le_rfl hl).join_left hs)
  rw [Purifies.change_exterior v.purity hx hl hd (hd.join_left ha.symm)]
  rw [join_assoc D E X,show join E X = L from hx.join_relative hl] at hi
  refine le_trans ?_ hi
  rw [join_assoc D R E,join_comm R E,← join_assoc]
  exact change_le hx le_rfl _ _ _

theorem history_eq (hx : Factor X) (hl : X ≤ L) (hd : Apart D L) (ha : Apart L R) :
    join (cap (join D R) L) X = cap (join D (meet L X.commutant)) R := by
  let E := meet L X.commutant
  have hs : Apart E X := (le_meet.mp le_rfl).2
  have hp : Apart (join (join D E) R) X :=
    ((hd.mono le_rfl hl).join_left hs).join_left (ha.symm.mono le_rfl hl)
  have he : cap (join (join D E) R) X = cap (join D R) L := by
    rw [cap,join_assoc D E R,join_comm E R,← join_assoc D R E,
      join_assoc (join D R) E X,show join E X = L from hx.join_relative hl,cap]
  rw [← he]
  have ht := congrArg VonNeumannAlgebra.commutant (hx.closedOver hp).cap_cap_eq
  rw [cap,VonNeumannAlgebra.commutant_commutant] at ht
  exact ht

theorem delete_merge (v : Vacuum Ω) (hx : Factor X) (hl : X ≤ L) (hy : Factor Y) (hu : Y ≤ R)
    (hd : Apart D L) (hr : Apart D R) (ha : Apart L R) (ht : (spatialGain Ω).test R) :
    change Ω X (cap (join D R) L) (cap D L) +
      change Ω Y (join (cap (join D R) L) X) (cap D R) ≤
        chargeAt Ω D (join D L) R := by
  let E := meet L X.commutant
  have he : E ≤ L := (le_meet.mp le_rfl).1
  have h₁ : D ≤ join D E := le_join_left _ _
  have h₂ : join D E ≤ join D L := join_mono le_rfl he
  have h₃ := hr.join_left ha
  have hc : chargeAt Ω D (join D L) R =
      chargeAt Ω D (join D E) R + chargeAt Ω (join D E) (join D L) R :=
    v.chain.inclusion h₁ h₂ h₃ ht
  rw [hc,add_comm (chargeAt _ _ _ _),history_eq hx hl hd ha]
  exact add_le_add (delete_left v hx hl hd hr ha (spatial_approximable ht))
    ((change_le hy hu _ _ _).trans (v.dual h₁ (h₃.mono h₂ le_rfl) ht))

theorem delete_merge_real (v : Vacuum Ω) (hx : Factor X) (hl : X ≤ L) (hy : Factor Y) (hu : Y ≤ R)
    (hd : Apart D L) (hr : Apart D R) (ha : Apart L R) (ht : (spatialGain Ω).test R)
    {B : ℝ} (hb : 0 ≤ B) (hc : chargeAt Ω D (join D L) R ≤ ENNReal.ofReal B) :
    mutualInfo Ω X (cap D L) - mutualInfo Ω X (cap (join D R) L) +
      (mutualInfo Ω Y (cap D R) - mutualInfo Ω Y (join (cap (join D R) L) X)) ≤ B := by
  exact (ENNReal.ofReal_le_ofReal_iff hb).mp
    (ENNReal.ofReal_add_le.trans ((delete_merge v hx hl hy hu hd hr ha ht).trans hc))

end UniqueCFT.Entropy.Isolated
end
