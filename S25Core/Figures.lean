prelude
import Init.Data.Nat.Basic

/-! The figures the documents publish that the core and its theorems read: the federation shape,
the Hot admission coefficient and the node-local timing defaults. A configuration that omits a
timing setting reads it here, so the figure and the rule that uses it move together. -/

namespace S25.Figures

/-! ## Federation shape -/

abbrev minT : Nat := 2
abbrev maxT : Nat := 8
abbrev coefficient : Nat := 2
abbrev offset : Nat := 1

/-- The federation size for threshold `t`. -/
def nOf (t : Nat) : Nat := coefficient * t - offset

/-! ## Hot admission coefficient -/

abbrev upperMultiple : Nat := 2
abbrev c0Numerator : Nat := 1

/-! ## Node-local timing defaults -/

abbrev defaultCombineSlack : Nat := 180
abbrev defaultDeliveryHorizon : Nat := 60

/-- The whole seconds of `(T + horizon, T + slack]`, the interval an export may fall in. -/
def exportWindow (horizon slack : Nat) : Nat := slack - horizon

def defaultExportWindow : Nat := exportWindow defaultDeliveryHorizon defaultCombineSlack

/-- At the defaults the horizon ends before the slack does. -/
theorem defaultWindowOpen : defaultDeliveryHorizon < defaultCombineSlack := by decide

end S25.Figures
