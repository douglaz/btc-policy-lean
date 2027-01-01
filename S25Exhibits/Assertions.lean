prelude
import S25Exhibits.Checkpoint
import S25Exhibits.Boundaries
import S25Exhibits.CarrierCases
import S25Exhibits.LinkCases
import S25Exhibits.FreezeCases
import S25Exhibits.RecoveryCases
import S25Exhibits.FeeCases

namespace S25.Exhibits

theorem normalHotPasses : normalHot = true := by decide

theorem duressDecisionPasses : duressDecision = true := by decide

theorem refusedDecisionPasses : refusedDecision = true := by decide

theorem preserveWitnessPasses : preserveWitness = true := by decide

theorem exactDispatchRetryPasses : exactDispatchRetry = true := by decide

theorem checkedSettlementRefreshPasses : checkedSettlementRefresh = true := by decide

theorem missingPrevoutRefusedPasses : missingPrevoutRefused = true := by decide

theorem sharedOutboxCapacityPasses : sharedOutboxCapacity = true := by decide
theorem partialsPassFullRelaysPasses : partialsPassFullRelays = true := by decide

theorem registrationClockPasses : registrationClock = true := by decide
theorem replayIndexExpiryPasses : replayIndexExpiry = true := by decide
theorem historyReservationPasses : historyReservation = true := by decide
theorem exactDecodedReplayPasses : exactDecodedReplay = true := by decide

theorem silentPrefixPasses : silentPrefix = true := by decide +kernel

theorem standaloneEscapePasses : standaloneEscape = true := by decide

theorem cpfpExportPasses : cpfpExport = true := by decide

theorem custodianExportPasses : custodianExport = true := by decide

theorem closedWindowRefusedPasses : closedWindowRefused = true := by decide
theorem zeroDelayRefusedPasses : zeroDelayRefused = true := by decide

theorem defaultWindowExportPasses : defaultWindowExport = true := by decide

theorem linkIdentityPasses : linkIdentity = true := by decide +kernel

theorem receiptBoundariesPasses : receiptBoundaries = true := by decide

theorem settledStillCapsPasses : settledStillCaps = true := by decide

theorem terminalSurvivesLaterSettlementPasses : terminalSurvivesLaterSettlement = true := by decide

theorem expiredRefreshCapacityPasses : expiredRefreshCapacity = true := by decide

theorem selectedPrunePasses : selectedPrune = true := by decide

theorem hotArmRacePasses : hotArmRace = true := by decide

theorem separateBackendResultPasses : separateBackendResult = true := by decide

set_option maxRecDepth 4096 in
theorem repeatedSettlementKeepsOneEntryPasses : repeatedSettlementKeepsOneEntry = true := by decide

set_option maxRecDepth 4096 in
theorem retriesStayBoundedPasses : retriesStayBounded = true := by decide

theorem dualSurfaceRefreshPasses : dualSurfaceRefresh = true := by decide

theorem remoteOnlySubmissionPasses : remoteOnlySubmission = true := by decide

set_option maxRecDepth 2048 in
theorem sharedMessagePasses : sharedMessage = true := by decide

theorem protectedValueBoundaryPasses : protectedValueBoundary = true := by decide

theorem dustThresholdsPasses : dustThresholds = true := by decide +kernel

theorem policyBeforeDustPasses : policyBeforeDust = true := by decide

theorem fanOutIsClassPasses : fanOutIsClass = true := by decide +kernel

theorem lineageWorkBoundPasses : lineageWorkBound = true := by decide

theorem frozenRefreshBlindPasses : frozenRefreshBlind = true := by decide

theorem tickWithoutBackendPasses : tickWithoutBackend = true := by decide

theorem stickyLockdownPasses : stickyLockdown = true := by decide

theorem unarmedTickSafePasses : unarmedTickSafe = true := by decide

theorem closedQuorumPremisesPasses : closedQuorumPremises = true := by decide

theorem closedQuorumDeniedPasses : closedQuorumDenied = true := by decide

theorem refusedPairPremisesPasses : refusedPairPremises = true := by decide

theorem refusedNeverOpensPasses : refusedNeverOpens = true := by decide

theorem uncheckedGroundingDeniedPasses : uncheckedGroundingDenied = true := by decide

theorem otherDestinationDeniedPasses : otherDestinationDenied = true := by decide

theorem insufficientQuorumDeniedPasses : insufficientQuorumDenied = true := by decide

theorem restoredValueDeniedPasses : restoredValueDenied = true := by decide

theorem rollbackRefundPremisesPasses : rollbackRefundPremises = true := by decide

theorem rawClockRefundPasses : rawClockRefund = true := by decide

theorem hotFeeBurnRefusedPasses : hotFeeBurnRefused = true := by decide

theorem hotFeeBurnWindowPasses : hotFeeBurnWindow = true := by decide

theorem localHoldPremisesPasses : localHoldPremises = true := by decide

theorem handoffChecksHoldPasses : handoffChecksHold = true := by decide

theorem badUserWitnessDeniedPasses : badUserWitnessDenied = true := by decide

theorem finalizedWitnessIdentityPasses : finalizedWitnessIdentity = true := by decide

theorem independentPendingSettlementPasses : independentPendingSettlement = true := by decide

theorem acceptedReplayUsesResidentCapPasses : acceptedReplayUsesResidentCap = true := by decide

theorem retirementAndFaultPasses : retirementAndFault = true := by decide

theorem exactAncestryCoveragePasses : exactAncestryCoverage = true := by decide

theorem refundedCommitmentStaysRetiredPasses : refundedCommitmentStaysRetired = true := by decide

theorem relayOutboxRetryPasses : relayOutboxRetry = true := by decide

theorem refusalFaultPrefixPasses : refusalFaultPrefix = true := by decide +kernel

theorem refusalCapacityDetailsPasses : refusalCapacityDetails = true := by decide +kernel

theorem channelRefusalDetailsPasses : channelRefusalDetails = true := by decide +kernel

theorem rulingOwnerHandoffPasses : rulingOwnerHandoff = true := by decide

theorem alternateDecisionPasses : alternateDecision = true := by decide

theorem alternateCapacityPasses : alternateCapacity = true := by decide

theorem outerStaleReceiptPasses : outerStaleReceipt = true := by decide

theorem outerPendingClaimPasses : outerPendingClaim = true := by decide

theorem alternateAllowancePasses : alternateAllowance = true := by decide

theorem signFramingAndSighashPasses : signFramingAndSighash = true := by decide
theorem rulingFanoutReservationPasses : rulingFanoutReservation = true := by decide +kernel
theorem channelHeaderPrecedencePasses : channelHeaderPrecedence = true := by decide +kernel
theorem channelReplayWindowPasses : channelReplayWindow = true := by decide +kernel
theorem bindsAtCommitPasses : bindsAtCommit = true := by decide +kernel

theorem refusedBeforeLockdownPasses : refusedBeforeLockdown = true := by decide +kernel

theorem countsInLockdownPasses : countsInLockdown = true := by decide +kernel

theorem bindsRefusedSpendPasses : bindsRefusedSpend = true := by decide +kernel

theorem refreshReplacementPasses : refreshReplacement = true := by decide +kernel

theorem refusalFaultPrecedencePasses : refusalFaultPrecedence = true := by decide +kernel
theorem decodedPolicyRefusalReplayPasses : decodedPolicyRefusalReplay = true := by decide +kernel

theorem partitionFreezePasses : partitionFreeze = true := by decide +kernel

theorem exposedShareFinalizesPasses : exposedShareFinalizes = true := by decide +kernel

theorem holderDecisionArmsOnDuressPasses : holderDecisionArmsOnDuress = true := by decide

theorem armedDeadlineNeverLaterPasses : armedDeadlineNeverLater = true := by decide

theorem lockdownOnlyEscapePasses : lockdownOnlyEscape = true := by decide

theorem closedWindowSlidesPasses : closedWindowSlides = true := by decide +kernel

theorem recoveryLockOnEveryInputPasses : recoveryLockOnEveryInput = true := by decide

theorem recoveryLockFormRefusedPasses : recoveryLockFormRefused = true := by decide

theorem floorFeeGrantedPasses : floorFeeGranted = true := by decide +kernel

theorem peerExportsForAllPasses : peerExportsForAll = true := by decide +kernel

theorem deliveryDecidedPasses : deliveryDecided = true := by decide +kernel

end S25.Exhibits
