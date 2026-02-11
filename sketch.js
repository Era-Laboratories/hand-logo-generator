let detector;
let video;
let hands = [];
let isDetecting = false; // Flag to prevent overlapping detections
let lastDetectedHands = []; // Store last frame with actual detection
let skippedFramesCount = 0; // Count consecutive skipped frames
let handsBuffer;
let capturedVideoFrame = null; // Captured video frame synchronized with hand data
let lerpedPositions = {}; // Store lerped positions for each hand and finger
let previousPositions = {}; // Store previous positions for drawing lines
let lerpedBasePositions = {}; // Store lerped base positions for rectangle mode
let lerpedPipPositions = {}; // Store lerped PIP positions for bezier curve mode
let fingerColors = {}; // Store assigned colors for each hand's fingers
let debugMode = false; // Global debug mode (toggled with 'd' key)
let debugHandDetection = false; // Debug mode for hand detection (checkbox)
let showRawHandData = false; // Show raw hand data points
let showIntersections = false; // Show intersection/overlap zones (default true to maintain current behavior)
let enableDrawHands = true; // Enable drawing hands (default true to maintain current behavior)
let normalizeHands = true; // Normalize hand positions to center of canvas
let handOrientation = 0; // 2D angle in degrees from wrist (0) to middle MCP (9)
let rawHandOrientation = 0; // Raw unfiltered hand orientation for debug comparison
let kalmanFilters = {}; // KalmanFilter2D instances per hand/finger: kalmanFilters[handIndex][fingerName] = { tip, base, pip }
let orientationFilters = {}; // OneEuroFilter instances per hand for orientation smoothing
let fingerSpread = {}; // Normalized finger spread per hand (0-1)
let lastFrameTime = 0; // Timestamp of last frame for dt calculation
const handBufferFrames = 0; // Number of frames to delay the visual (0 = no delay, use most recent hand data)

// Save PNG countdown state
let saveCountdown = -1; // -1 means not counting down, >= 0 means counting down
let saveCountdownStartTime = 0;
let saveCountdownDelay = 3; // Default delay in seconds

// Paper.js shape storage - stores Paper.js shapes per hand and finger
let paperShapes = {}; // Structure: paperShapes[handIndex][fingerName] = { shape: paperObject, type: 'rect'|'circle'|'bezier', color: colorString }

// FPS history for line graph
let fpsHistory = [];
const fpsHistoryMaxLength = 60; // Store last 60 frames (~1 second at 60fps)

// Hand outline image for calibration
let handOutlineImg;


// ============================================================================
// Slider Configuration - Set defaults and ranges here
// ============================================================================
const SLIDER_CONFIG = {
  strokeWeight: {
    min: 20,
    max: 60,
    default: 38,
    label: 'Stroke Weight'
  },
  easing: {
    min: 3,
    max: 100,
    default: 25,
    label: 'Easing',
    suffix: '%'
  },
  skipFrames: {
    min: 0,
    max: 90,
    default: 0,
    label: 'Skip Handpose Analysis',
    suffix: '%'
  }
};

// p5 slider objects
let strokeWeightSlider;
let easingSlider;
let skipFramesSlider;
let strokeWeightLabel;
let easingLabel;
let skipFramesLabel;

// ============================================================================
// Hand Frame Buffer System
// ============================================================================
let handFrameBuffer = []; // Buffer to store hand data for each frame
let frameSkipCounter = 0; // Counter to track frame skipping
let frameBufferDebugInfo = {
  bufferSize: 0,
  targetIndex: -1,
  targetFrameHasData: false,
  interpolationUsed: false,
  gapBefore: -1,
  gapAfter: -1,
  beforeIndex: -1,
  afterIndex: -1,
  interpolationFactor: 0,
  handsReturned: 0
};

// Color palette
const COLOR_PALETTE = [
  "#70E6B2", // mint green
  "#78A699", // dark teal
  "#86CAF1", // light blue
  "#BFFF10", // neon lime
  "#CA9DD4", // lavender
  "#F5F557", // soft yellow
  "#F945A6", // hot pink
  "#FFD263"  // warm yellow / amber
];

// Color mapping table for intersections
// Maps pairs of colors (sorted alphabetically for consistency) to the resulting intersection color
// Format: 'color1,color2' -> 'resultColor'
// Colors are sorted alphabetically so order doesn't matter (e.g., '#006258,#1216F6' is the same as '#1216F6,#006258')
const INTERSECTION_COLOR_MAP = {
  // Add your color combinations here
  // Example entries (uncomment and modify as needed):
  // '#006258,#1216f6': '#404080', // dark teal + bright blue
  // '#006258,#cfb4f4': '#6a7ba6', // dark teal + light purple
  // '#006258,#d0ef08': '#507e83', // dark teal + chartreuse
  // '#006258,#ff4618': '#805638', // dark teal + vibrant orange
  // '#006258,#ffa4f7': '#8083a7', // dark teal + light pink
  // '#006258,#ffb574': '#808966', // dark teal + light orange
  // '#1216f6,#cfb4f4': '#6f65fa', // bright blue + light purple
  // '#1216f6,#d0ef08': '#718284', // bright blue + chartreuse
  // '#1216f6,#ff4618': '#892e87', // bright blue + vibrant orange
  // '#1216f6,#ffa4f7': '#895df7', // bright blue + light pink
  // '#1216f6,#ffb574': '#8965b5', // bright blue + light orange
  // '#cfb4f4,#d0ef08': '#d1d1f6', // light purple + chartreuse
  // '#cfb4f4,#ff4618': '#e77d86', // light purple + vibrant orange
  // '#cfb4f4,#ffa4f7': '#e7acf5', // light purple + light pink
  // '#cfb4f4,#ffb574': '#e7d4b4', // light purple + light orange
  // '#d0ef08,#ff4618': '#e79a13', // chartreuse + vibrant orange
  // '#d0ef08,#ffa4f7': '#e7c97f', // chartreuse + light pink
  // '#d0ef08,#ffb574': '#e7d23e', // chartreuse + light orange
  // '#ff4618,#ffa4f7': '#ff7587', // vibrant orange + light pink
  // '#ff4618,#ffb574': '#ff7e46', // vibrant orange + light orange
  // '#ffa4f7,#ffb574': '#ffb0b5', // light pink + light orange
  // If a combination is not in this map, it will default to black (#000000)
};

// Helper function to get intersection color from two source colors
function getIntersectionColor(color1, color2) {
  // Normalize colors (ensure they're in the same format)
  const c1 = color1.toLowerCase();
  const c2 = color2.toLowerCase();
  
  // Create a consistent key (sort colors alphabetically so order doesn't matter)
  const key = [c1, c2].sort().join(',');
  
  // Check if we have a mapping
  if (INTERSECTION_COLOR_MAP[key]) {
    return INTERSECTION_COLOR_MAP[key];
  }
  
  // Default to black if no mapping is specified
  return '#000000';
}

// Finger tip landmark indices
const FINGER_TIPS = {
  thumb: 4,
  index: 8,
  middle: 12,
  ring: 16,
  pinky: 20
};

// Finger base landmark indices
const FINGER_BASES = {
  thumb: 2,  // IP joint for thumb (was PIP, now base)
  index: 5,
  middle: 9,
  ring: 13,
  pinky: 17
};

// Lower knuckle (PIP) landmark indices
const FINGER_PIPS = {
  thumb: 3,  // DIP joint for thumb (next knuckle after IP)
  index: 6,
  middle: 10,
  ring: 14,
  pinky: 18
};

// Finger length multipliers for relative length comparison
// Accounts for different finger types having different typical lengths
const FINGER_LENGTH_MULTIPLIERS = {
  thumb: 0.75,   // Thumb is typically shorter
  index: 1.0,   // Index finger as baseline
  middle: 1.2,  // Middle finger is typically longest
  ring: 1.0,    // Ring finger similar to index
  pinky: 0.8    // Pinky is typically shorter
};

// ============================================================================
// Hand Closeness System
// ============================================================================

// Hand landmark indices for closeness calculation
// 0: wrist, 5: index MCP, 9: middle MCP, 17: pinky MCP
const HAND_CLOSENESS = {
  WRIST: 0,
  INDEX_MCP: 5,
  MIDDLE_MCP: 9,
  PINKY_MCP: 17
};

// Palm landmark indices (all nodes on the palm)
// 0: wrist, 2: thumb MCP, 5: index MCP, 9: middle MCP, 13: ring MCP, 17: pinky MCP
const PALM_LANDMARKS = [0, 2, 5, 9, 13, 17];

// Hand closeness state - per hand index
let handClosenessState = {}; // Structure: handClosenessState[handIndex] = { ... }

// Calibration state - per hand index
let calibrationState = {}; // Structure: calibrationState[handIndex] = { ... }

// Helper function to get or create hand closeness state for a hand
function getHandClosenessState(handIndex) {
  if (!handClosenessState[handIndex]) {
    handClosenessState[handIndex] = {
      rawScaleBuffer: [], // Rolling buffer of rawScale values (last 120 frames)
      bufferSize: 120,
      lastRawScale: 0,
      smoothedCloseness: 0, // EMA-smoothed closeness value [0,1]
      emaAlpha: 0.15 // EMA smoothing factor (lower = smoother)
    };
  }
  return handClosenessState[handIndex];
}

// Helper function to get or create calibration state for a hand
function getCalibrationState(handIndex) {
  if (!calibrationState[handIndex]) {
    calibrationState[handIndex] = {
      isCalibrated: false,
      isCalibrating: false,
      cleanDistances: {}, // Store clean baseline distances between palm nodes
      cleanRawScale: 0, // Store clean baseline raw scale value
      stabilityBuffer: [], // Buffer to check if hand is still
      stabilityBufferSize: 30, // Number of frames to check for stability
      stabilityThreshold: 0.08 // Maximum allowed change in distances for stability (8%)
    };
  }
  return calibrationState[handIndex];
}

// ============================================================================
// Hand Frame Buffer System Functions
// ============================================================================

/**
 * Interpolate between two hand landmark arrays
 * @param {Array} landmarks1 - First set of landmarks (21 points, each [x, y, z])
 * @param {Array} landmarks2 - Second set of landmarks
 * @param {number} t - Interpolation factor (0 = landmarks1, 1 = landmarks2)
 * @returns {Array} Interpolated landmarks
 */
function interpolateLandmarks(landmarks1, landmarks2, t) {
  if (!landmarks1 || !landmarks2 || landmarks1.length !== landmarks2.length) {
    return landmarks1 || landmarks2 || [];
  }
  
  const interpolated = [];
  for (let i = 0; i < landmarks1.length; i++) {
    const p1 = landmarks1[i];
    const p2 = landmarks2[i];
    interpolated.push([
      p1[0] + (p2[0] - p1[0]) * t,
      p1[1] + (p2[1] - p1[1]) * t,
      p1[2] + (p2[2] - p1[2]) * t
    ]);
  }
  return interpolated;
}

/**
 * Interpolate between two hand objects
 * @param {Object} hand1 - First hand object with landmarks and handInViewConfidence
 * @param {Object} hand2 - Second hand object
 * @param {number} t - Interpolation factor (0 = hand1, 1 = hand2)
 * @returns {Object} Interpolated hand object
 */
function interpolateHand(hand1, hand2, t) {
  if (!hand1 || !hand2) {
    return hand1 || hand2 || null;
  }
  
  const interpolatedLandmarks = interpolateLandmarks(hand1.landmarks, hand2.landmarks, t);
  const interpolatedConfidence = hand1.handInViewConfidence + 
                                 (hand2.handInViewConfidence - hand1.handInViewConfidence) * t;
  
  return {
    landmarks: interpolatedLandmarks,
    handInViewConfidence: interpolatedConfidence
  };
}

/**
 * Interpolate between two arrays of hands
 * @param {Array} hands1 - First array of hand objects
 * @param {Array} hands2 - Second array of hand objects
 * @param {number} t - Interpolation factor (0 = hands1, 1 = hands2)
 * @returns {Array} Interpolated array of hand objects
 */
function interpolateHands(hands1, hands2, t) {
  // For simplicity, interpolate the first hand from each array
  // (could be extended to handle multiple hands and matching)
  if (hands1.length === 0 && hands2.length === 0) {
    return [];
  }
  if (hands1.length === 0) {
    return hands2;
  }
  if (hands2.length === 0) {
    return hands1;
  }
  
  // Interpolate first hand from each array
  const interpolatedHand = interpolateHand(hands1[0], hands2[0], t);
  return interpolatedHand ? [interpolatedHand] : [];
}

/**
 * Get hand data from the buffer, delayed by handBufferFrames
 * If the target frame has no hand data, interpolate between surrounding frames if gap is small enough
 * @returns {Array} Array of hand objects with landmarks, or empty array if no valid data
 */
function getBufferedHands() {
  const bufferSize = handFrameBuffer.length;
  
  // Reset debug info
  frameBufferDebugInfo = {
    bufferSize: bufferSize,
    targetIndex: -1,
    targetFrameHasData: false,
    interpolationUsed: false,
    gapBefore: -1,
    gapAfter: -1,
    beforeIndex: -1,
    afterIndex: -1,
    interpolationFactor: 0,
    handsReturned: 0
  };
  
  // Need at least handBufferFrames frames in buffer (or 1 frame if handBufferFrames is 0)
  const minBufferSize = handBufferFrames > 0 ? handBufferFrames : 1;
  if (bufferSize < minBufferSize) {
    return [];
  }
  
  // Get the frame that's handBufferFrames frames ago
  // If handBufferFrames is 0, use the most recent frame (last index)
  const targetIndex = handBufferFrames > 0 ? bufferSize - handBufferFrames : bufferSize - 1;
  const targetFrame = handFrameBuffer[targetIndex];
  
  frameBufferDebugInfo.targetIndex = targetIndex;
  
  // If target frame has hand data, return it
  if (targetFrame && targetFrame.hands && targetFrame.hands.length > 0) {
    frameBufferDebugInfo.targetFrameHasData = true;
    frameBufferDebugInfo.handsReturned = targetFrame.hands.length;
    return targetFrame.hands;
  }
  
  frameBufferDebugInfo.targetFrameHasData = false;
  
  // Target frame has no hands - look for nearest frames with hands
  let beforeIndex = -1;
  let afterIndex = -1;
  
  // Look backwards for nearest frame with hands
  for (let i = targetIndex - 1; i >= 0; i--) {
    if (handFrameBuffer[i] && handFrameBuffer[i].hands && handFrameBuffer[i].hands.length > 0) {
      beforeIndex = i;
      break;
    }
  }
  
  // Look forwards for nearest frame with hands
  for (let i = targetIndex + 1; i < bufferSize; i++) {
    if (handFrameBuffer[i] && handFrameBuffer[i].hands && handFrameBuffer[i].hands.length > 0) {
      afterIndex = i;
      break;
    }
  }
  
  // Calculate gaps
  const gapBefore = beforeIndex >= 0 ? targetIndex - beforeIndex : Infinity;
  const gapAfter = afterIndex >= 0 ? afterIndex - targetIndex : Infinity;
  const maxGap = Math.max(gapBefore, gapAfter);
  
  frameBufferDebugInfo.beforeIndex = beforeIndex;
  frameBufferDebugInfo.afterIndex = afterIndex;
  frameBufferDebugInfo.gapBefore = gapBefore !== Infinity ? gapBefore : -1;
  frameBufferDebugInfo.gapAfter = gapAfter !== Infinity ? gapAfter : -1;
  
  // Only interpolate if gap is within handBufferFrames and we have data on both sides
  if (beforeIndex >= 0 && afterIndex >= 0 && maxGap <= handBufferFrames) {
    const beforeFrame = handFrameBuffer[beforeIndex];
    const afterFrame = handFrameBuffer[afterIndex];
    const beforeHand = beforeFrame.hands[0];
    const afterHand = afterFrame.hands[0];
    
    if (beforeHand && afterHand) {
      const totalGap = afterIndex - beforeIndex;
      const t = (targetIndex - beforeIndex) / totalGap;
      
      frameBufferDebugInfo.interpolationUsed = true;
      frameBufferDebugInfo.interpolationFactor = t;
      
      const interpolatedLandmarks = interpolateLandmarks(
        beforeHand.landmarks,
        afterHand.landmarks,
        t
      );
      
      frameBufferDebugInfo.handsReturned = 1;
      return [{
        landmarks: interpolatedLandmarks,
        handInViewConfidence: beforeHand.handInViewConfidence + 
                             (afterHand.handInViewConfidence - beforeHand.handInViewConfidence) * t
      }];
    }
  }
  
  // Can't interpolate - return empty (target frame has no hands)
  frameBufferDebugInfo.handsReturned = 0;
  return [];
}

/**
 * Add current hand data to the frame buffer
 * Store reference (not deep copy) for performance
 */
function addToHandBuffer(handsData) {
  handFrameBuffer.push({
    hands: handsData || [] // Store reference, not deep copy
  });
  
  // Keep buffer size to exactly handBufferFrames (or 1 if handBufferFrames is 0)
  const maxBufferSize = handBufferFrames > 0 ? handBufferFrames : 1;
  if (handFrameBuffer.length > maxBufferSize) {
    handFrameBuffer.shift();
  }
}

/**
 * Replace the last N frames in the buffer with new data
 * Used to replace skipped frames with interpolated values
 */
function replaceLastFramesInBuffer(count, newFramesData) {
  // Remove last N frames
  for (let i = 0; i < count && handFrameBuffer.length > 0; i++) {
    handFrameBuffer.pop();
  }
  
  // Add new frames (in reverse order since we're adding to end)
  for (let i = 0; i < newFramesData.length; i++) {
    handFrameBuffer.push({
      hands: newFramesData[i] || []
    });
  }
  
  // Ensure buffer doesn't exceed max size (or 1 if handBufferFrames is 0)
  const maxBufferSize = handBufferFrames > 0 ? handBufferFrames : 1;
  while (handFrameBuffer.length > maxBufferSize) {
    handFrameBuffer.shift();
  }
}

// ============================================================================
// Utility Functions
// ============================================================================

/**
 * Compute 2D Euclidean distance between two points [x, y]
 */
function dist2D(p1, p2) {
  const dx = p1[0] - p2[0];
  const dy = p1[1] - p2[1];
  return Math.sqrt(dx * dx + dy * dy);
}

/**
 * Calculate the angle at point p2 between points p1, p2, p3
 * Returns angle in degrees (0-180)
 * @param {Array} p1 - First point [x, y]
 * @param {Array} p2 - Middle point (vertex) [x, y]
 * @param {Array} p3 - Third point [x, y]
 * @returns {number} Angle in degrees
 */
function calculateAngle(p1, p2, p3) {
  // Vector from p2 to p1
  const v1x = p1[0] - p2[0];
  const v1y = p1[1] - p2[1];
  
  // Vector from p2 to p3
  const v2x = p3[0] - p2[0];
  const v2y = p3[1] - p2[1];
  
  // Calculate dot product
  const dot = v1x * v2x + v1y * v2y;
  
  // Calculate magnitudes
  const mag1 = Math.sqrt(v1x * v1x + v1y * v1y);
  const mag2 = Math.sqrt(v2x * v2x + v2y * v2y);
  
  // Avoid division by zero
  if (mag1 === 0 || mag2 === 0) {
    return 0;
  }
  
  // Calculate angle in radians, then convert to degrees
  const cosAngle = dot / (mag1 * mag2);
  // Clamp to [-1, 1] to avoid numerical errors
  const clampedCos = Math.max(-1, Math.min(1, cosAngle));
  const angleRad = Math.acos(clampedCos);
  const angleDeg = degrees(angleRad);
  
  return angleDeg;
}

/**
 * Clamp value to [0, 1] range
 */
function clamp01(value) {
  return Math.max(0, Math.min(1, value));
}

/**
 * Compute percentile of a sorted array
 * @param {Array} arr - Sorted array of numbers
 * @param {number} p - Percentile (0-100)
 * @returns {number} Percentile value
 */
function percentile(arr, p) {
  if (arr.length === 0) return 0;
  if (arr.length === 1) return arr[0];
  
  const index = (p / 100) * (arr.length - 1);
  const lower = Math.floor(index);
  const upper = Math.ceil(index);
  const weight = index - lower;
  
  return arr[lower] * (1 - weight) + arr[upper] * weight;
}

/**
 * EMA (Exponential Moving Average) helper
 * @param {number} prev - Previous EMA value
 * @param {number} next - New value to incorporate
 * @param {number} alpha - Smoothing factor (0-1, lower = smoother)
 * @returns {number} Updated EMA value
 */
function emaNext(prev, next, alpha) {
  return prev + alpha * (next - prev);
}

/**
 * Create an EMA tracker object
 * @param {number} alpha - Smoothing factor (0-1)
 * @param {number} initialValue - Initial value
 * @returns {Object} EMA tracker with { value, update(x), setAlpha(a) }
 */
function createEMA(alpha, initialValue = 0) {
  return {
    value: initialValue,
    update: function(x) {
      this.value = emaNext(this.value, x, alpha);
      return this.value;
    },
    setAlpha: function(a) {
      alpha = a;
    }
  };
}

// ============================================================================
// Signal Processing Filters (ported from namllo)
// ============================================================================

/**
 * One-Euro Filter — adaptive low-pass filter for noisy real-time signals.
 * Heavy smoothing when still (kills jitter), light when moving (preserves response).
 * Handles angle wrap-around at -π/π boundary.
 */
class OneEuroFilter {
  constructor(minCutoff = 0.8, beta = 0.007, dCutoff = 1.0) {
    this.minCutoff = minCutoff;
    this.beta = beta;
    this.dCutoff = dCutoff;
    this.xPrev = null;
    this.dxPrev = 0;
    this.tPrev = 0;
  }

  _alpha(cutoff, dt) {
    const tau = 1.0 / (2 * Math.PI * cutoff);
    return 1.0 / (1.0 + tau / dt);
  }

  filter(x, timestamp) {
    if (this.xPrev === null) {
      this.xPrev = x;
      this.tPrev = timestamp;
      return x;
    }

    const dt = Math.max((timestamp - this.tPrev) / 1000, 0.001); // seconds
    this.tPrev = timestamp;

    // Handle angle wrap-around before filtering
    let dx = x - this.xPrev;
    if (dx > Math.PI) dx -= 2 * Math.PI;
    if (dx < -Math.PI) dx += 2 * Math.PI;
    // Work in unwrapped space
    const xUnwrapped = this.xPrev + dx;

    // Derivative (smoothed)
    const edx = (xUnwrapped - this.xPrev) / dt;
    const adx = this._alpha(this.dCutoff, dt);
    this.dxPrev = adx * edx + (1 - adx) * this.dxPrev;

    // Adaptive cutoff: higher speed → higher cutoff → less smoothing
    const cutoff = this.minCutoff + this.beta * Math.abs(this.dxPrev);
    const a = this._alpha(cutoff, dt);

    this.xPrev = a * xUnwrapped + (1 - a) * this.xPrev;
    return this.xPrev;
  }

  reset() {
    this.xPrev = null;
    this.dxPrev = 0;
    this.tPrev = 0;
  }
}

/**
 * 2D Kalman Filter with constant-velocity model.
 * State: [x, y, vx, vy], Measurement: [x, y]
 * Handles variable frame timing, gives clean velocity estimates from noisy landmarks.
 */
class KalmanFilter2D {
  constructor(processNoise = 2.0, measurementNoise = 0.005) {
    // State vector [x, y, vx, vy]
    this.s = new Float64Array(4);
    // Covariance matrix 4x4 (row-major)
    this.P = new Float64Array(16);
    this.q = processNoise;   // process noise intensity
    this.r = measurementNoise; // measurement noise intensity
    this.initialized = false;
  }

  predict(dt) {
    if (!this.initialized || dt <= 0) return;
    const s = this.s, P = this.P, q = this.q;
    const dt2 = dt * dt, dt3 = dt2 * dt;

    // State prediction: position += velocity * dt
    s[0] += s[2] * dt;
    s[1] += s[3] * dt;

    // Covariance prediction: P' = F·P·F^T + Q
    // F·P (row0 += dt·row2, row1 += dt·row3)
    const fp = new Float64Array(16);
    for (let j = 0; j < 4; j++) {
      fp[j]      = P[j]      + dt * P[8 + j];
      fp[4 + j]  = P[4 + j]  + dt * P[12 + j];
      fp[8 + j]  = P[8 + j];
      fp[12 + j] = P[12 + j];
    }
    // (F·P)·F^T (col0 += dt·col2, col1 += dt·col3)
    for (let i = 0; i < 4; i++) {
      const row = i * 4;
      P[row]     = fp[row]     + dt * fp[row + 2];
      P[row + 1] = fp[row + 1] + dt * fp[row + 3];
      P[row + 2] = fp[row + 2];
      P[row + 3] = fp[row + 3];
    }
    // Add process noise Q (continuous white-noise acceleration model)
    P[0]  += q * dt3 / 3;  P[2]  += q * dt2 / 2;
    P[5]  += q * dt3 / 3;  P[7]  += q * dt2 / 2;
    P[8]  += q * dt2 / 2;  P[10] += q * dt;
    P[13] += q * dt2 / 2;  P[15] += q * dt;
  }

  update(mx, my) {
    if (!this.initialized) {
      this.s[0] = mx; this.s[1] = my; this.s[2] = 0; this.s[3] = 0;
      this.P.fill(0);
      this.P[0] = this.r; this.P[5] = this.r;   // position uncertainty
      this.P[10] = 1; this.P[15] = 1;            // velocity uncertainty (high)
      this.initialized = true;
      return;
    }
    const s = this.s, P = this.P, r = this.r;

    // Innovation: z - H·x
    const yx = mx - s[0], yy = my - s[1];

    // S = H·P·H^T + R  (2×2: top-left block of P + R·I)
    const s00 = P[0] + r, s01 = P[1];
    const s10 = P[4],     s11 = P[5] + r;
    const det = s00 * s11 - s01 * s10;
    if (Math.abs(det) < 1e-12) return;
    const id = 1 / det;

    // Kalman gain K = P·H^T·S^-1  (4×2)
    const K = new Float64Array(8);
    for (let i = 0; i < 4; i++) {
      const p0 = P[i * 4], p1 = P[i * 4 + 1];
      K[i * 2]     = (p0 * s11 - p1 * s10) * id;
      K[i * 2 + 1] = (p1 * s00 - p0 * s01) * id;
    }

    // State update: x += K·innovation
    for (let i = 0; i < 4; i++) {
      s[i] += K[i * 2] * yx + K[i * 2 + 1] * yy;
    }

    // Covariance update: P = (I - K·H)·P
    const Po = Float64Array.from(P);
    for (let i = 0; i < 4; i++) {
      for (let j = 0; j < 4; j++) {
        let v = 0;
        for (let k = 0; k < 4; k++) {
          const ikh = (i === k ? 1 : 0) - (k === 0 ? K[i * 2] : 0) - (k === 1 ? K[i * 2 + 1] : 0);
          v += ikh * Po[k * 4 + j];
        }
        P[i * 4 + j] = v;
      }
    }
  }

  get x() { return this.s[0]; }
  get y() { return this.s[1]; }
  get vx() { return this.s[2]; }
  get vy() { return this.s[3]; }
  get speed() { return Math.sqrt(this.s[2] ** 2 + this.s[3] ** 2); }
  get isReady() { return this.initialized; }

  reset() {
    this.s.fill(0);
    this.P.fill(0);
    this.initialized = false;
  }
}

/**
 * Collect all distances between palm landmarks
 * @param {Array} landmarks - Array of 21 landmarks, each [x, y, z]
 * @returns {Object} Object with keys like "0-5" (wrist to index MCP) and distance values
 */
function collectPalmDistances(landmarks) {
  if (!landmarks || landmarks.length < 21) return {};
  
  const distances = {};
  
  // Calculate all pairwise distances between palm landmarks
  for (let i = 0; i < PALM_LANDMARKS.length; i++) {
    for (let j = i + 1; j < PALM_LANDMARKS.length; j++) {
      const idx1 = PALM_LANDMARKS[i];
      const idx2 = PALM_LANDMARKS[j];
      const key = `${idx1}-${idx2}`;
      const dist = dist2D(landmarks[idx1], landmarks[idx2]);
      distances[key] = dist;
    }
  }
  
  return distances;
}

/**
 * Check if hand is relatively still by comparing current distances to recent history
 * Resets buffer if hand is not stable
 * @param {Array} landmarks - Array of 21 landmarks
 * @param {number} handIndex - Index of the hand (0, 1, etc.)
 * @returns {boolean} True if hand appears stable
 */
function isHandStable(landmarks, handIndex) {
  const currentDistances = collectPalmDistances(landmarks);
  const state = getCalibrationState(handIndex);
  
  // Need at least one previous frame to compare
  if (state.stabilityBuffer.length === 0) {
    // First frame - add it to buffer
    state.stabilityBuffer.push(currentDistances);
    return false; // Not stable yet, need more frames
  }
  
  // Check if current frame is stable relative to existing buffer
  const threshold = state.stabilityThreshold;
  const keys = Object.keys(currentDistances);
  let isStable = true;
  
  // Check if current distances are stable relative to buffer
  for (const key of keys) {
    const currentValue = currentDistances[key];
    if (currentValue === 0) {
      isStable = false;
      break;
    }
    
    // Check variation between current frame and buffer
    let minVal = currentValue;
    let maxVal = currentValue;
    
    for (const bufferDistances of state.stabilityBuffer) {
      const val = bufferDistances[key];
      if (val === undefined) {
        isStable = false;
        break;
      }
      minVal = Math.min(minVal, val);
      maxVal = Math.max(maxVal, val);
    }
    
    if (!isStable) break;
    
    // Check if variation is within threshold
    const variation = (maxVal - minVal) / currentValue;
    if (variation > threshold) {
      isStable = false;
      break;
    }
  }
  
  if (isStable) {
    // Hand is stable - add current frame to buffer
    state.stabilityBuffer.push(currentDistances);
    
    // Maintain buffer size
    if (state.stabilityBuffer.length > state.stabilityBufferSize) {
      state.stabilityBuffer.shift();
    }
    
    // Check if we have enough stable frames
    return state.stabilityBuffer.length >= state.stabilityBufferSize;
  } else {
    // Hand is not stable - reset buffer
    state.stabilityBuffer = [];
    // Add current frame as starting point
    state.stabilityBuffer.push(currentDistances);
    return false;
  }
}

/**
 * Calibrate hand scale by collecting clean baseline measurements
 * @param {Array} landmarks - Array of 21 landmarks
 * @param {number} handIndex - Index of the hand (0, 1, etc.)
 * @returns {boolean} True if calibration was successful
 */
function calibrateHandScale(landmarks, handIndex) {
  if (!landmarks || landmarks.length < 21) return false;
  
  const state = getCalibrationState(handIndex);
  
  // Check if hand is stable
  if (!isHandStable(landmarks, handIndex)) {
    return false;
  }
  
  // Collect clean baseline distances
  state.cleanDistances = collectPalmDistances(landmarks);
  
  // Calculate clean raw scale using the original method
  const wrist = landmarks[HAND_CLOSENESS.WRIST];
  const indexMCP = landmarks[HAND_CLOSENESS.INDEX_MCP];
  const middleMCP = landmarks[HAND_CLOSENESS.MIDDLE_MCP];
  const pinkyMCP = landmarks[HAND_CLOSENESS.PINKY_MCP];
  
  const palmWidth = dist2D(indexMCP, pinkyMCP);
  const palmLength = dist2D(wrist, middleMCP);
  const wristToIndex = dist2D(wrist, indexMCP);
  const wristToPinky = dist2D(wrist, pinkyMCP);
  
  state.cleanRawScale = (palmWidth + palmLength + wristToIndex + wristToPinky) / 4;
  
  state.isCalibrated = true;
  state.isCalibrating = false;
  
  return true;
}

/**
 * Compute raw hand scale from 2D landmark distances
 * Uses calibration baseline to compute relative scale values
 * Note: Always uses hand 0's calibration data for all hands
 * @param {Array} landmarks - Array of 21 landmarks, each [x, y, z]
 * @param {number} handIndex - Index of the hand (0, 1, etc.) - used for per-hand state, but calibration comes from hand 0
 * @returns {number} Raw scale value (larger when hand is closer)
 */
function computeHandScale(landmarks, handIndex) {
  if (!landmarks || landmarks.length < 21) return 0;
  
  // Always use hand 0's calibration data for all hands
  const calibrationState = getCalibrationState(0);
  
  // If not calibrated, use original method
  if (!calibrationState.isCalibrated) {
    const wrist = landmarks[HAND_CLOSENESS.WRIST];
    const indexMCP = landmarks[HAND_CLOSENESS.INDEX_MCP];
    const middleMCP = landmarks[HAND_CLOSENESS.MIDDLE_MCP];
    const pinkyMCP = landmarks[HAND_CLOSENESS.PINKY_MCP];
    
    const palmWidth = dist2D(indexMCP, pinkyMCP);
    const palmLength = dist2D(wrist, middleMCP);
    const wristToIndex = dist2D(wrist, indexMCP);
    const wristToPinky = dist2D(wrist, pinkyMCP);
    
    return (palmWidth + palmLength + wristToIndex + wristToPinky) / 4;
  }
  
  // Collect current palm distances
  const currentDistances = collectPalmDistances(landmarks);
  const cleanDistances = calibrationState.cleanDistances;
  
  // Calculate relative values for each distance
  const relativeValues = [];
  
  for (const key in currentDistances) {
    const currentValue = currentDistances[key];
    const cleanValue = cleanDistances[key];
    
    if (cleanValue && cleanValue > 0) {
      const relativeValue = currentValue / cleanValue;
      relativeValues.push(relativeValue);
    }
  }
  
  // If we don't have enough relative values, fall back to original method
  if (relativeValues.length < 3) {
    const wrist = landmarks[HAND_CLOSENESS.WRIST];
    const indexMCP = landmarks[HAND_CLOSENESS.INDEX_MCP];
    const middleMCP = landmarks[HAND_CLOSENESS.MIDDLE_MCP];
    const pinkyMCP = landmarks[HAND_CLOSENESS.PINKY_MCP];
    
    const palmWidth = dist2D(indexMCP, pinkyMCP);
    const palmLength = dist2D(wrist, middleMCP);
    const wristToIndex = dist2D(wrist, indexMCP);
    const wristToPinky = dist2D(wrist, pinkyMCP);
    
    return (palmWidth + palmLength + wristToIndex + wristToPinky) / 4;
  }
  
  // Sort relative values and take the 3 largest
  relativeValues.sort((a, b) => b - a);
  const topThree = relativeValues.slice(0, 3);
  
  // Calculate average of top 3
  const avgRelative = topThree.reduce((sum, val) => sum + val, 0) / topThree.length;
  
  // Multiply clean raw scale by average relative value (using hand 0's calibration)
  return calibrationState.cleanRawScale * avgRelative;
}

/**
 * Update hand closeness system
 * Should be called each frame when a hand is detected
 * @param {Array} landmarks - Array of 21 landmarks
 * @param {number} handIndex - Index of the hand (0, 1, etc.)
 */
function updateHandCloseness(landmarks, handIndex) {
  const state = getHandClosenessState(handIndex);
  
  // Compute raw scale from current hand pose
  const rawScale = computeHandScale(landmarks, handIndex);
  state.lastRawScale = rawScale;
  
  // Add to rolling buffer
  state.rawScaleBuffer.push(rawScale);
  
  // Maintain buffer size
  if (state.rawScaleBuffer.length > state.bufferSize) {
    state.rawScaleBuffer.shift(); // Remove oldest value
  }
  
  // Need at least a few samples before computing percentiles
  if (state.rawScaleBuffer.length < 10) {
    // Not enough data yet, use simple normalization
    state.smoothedCloseness = emaNext(state.smoothedCloseness, 0.5, state.emaAlpha);
    return;
  }
  
  // Compute robust min/max using percentiles (p10 and p90)
  const sorted = [...state.rawScaleBuffer].sort((a, b) => a - b);
  const p10 = percentile(sorted, 10);
  const p90 = percentile(sorted, 90);
  
  // Compute normalized closeness [0, 1]
  let closeness = 0;
  const range = p90 - p10;
  
  if (range > 0.001) { // Avoid division by zero
    closeness = (rawScale - p10) / range;
    closeness = clamp01(closeness);
  } else {
    // Degenerate case: all values are very similar
    // Use middle of range as default
    closeness = 0.5;
  }
  
  // Apply EMA smoothing
  state.smoothedCloseness = emaNext(state.smoothedCloseness, closeness, state.emaAlpha);
}

/**
 * Handle case when no hand is detected for a specific hand
 * Slowly decay smoothedCloseness toward 0
 * @param {number} handIndex - Index of the hand
 */
function updateHandClosenessNoHand(handIndex) {
  const state = getHandClosenessState(handIndex);
  // EMA toward 0 (no hand = not close)
  state.smoothedCloseness = emaNext(state.smoothedCloseness, 0, state.emaAlpha);
  // Don't add to buffer, but keep last rawScale
}

/**
 * Get current hand closeness value [0, 1]
 * @param {number} handIndex - Index of the hand (0, 1, etc.)
 * @returns {number} Smoothed closeness value, 0 = far, 1 = close
 */
function getHandCloseness(handIndex) {
  const state = getHandClosenessState(handIndex);
  return state.smoothedCloseness;
}

/**
 * Get raw scale value (for debugging)
 * @param {number} handIndex - Index of the hand (0, 1, etc.)
 * @returns {number} Last computed raw scale
 */
function getRawHandScale(handIndex) {
  const state = getHandClosenessState(handIndex);
  return state.lastRawScale;
}

// Function to shuffle array (Fisher-Yates shuffle)
function shuffleArray(array) {
  let shuffled = [...array];
  for (let i = shuffled.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [shuffled[i], shuffled[j]] = [shuffled[j], shuffled[i]];
  }
  return shuffled;
}

// Function to assign colors to fingers, ensuring all palette colors are used before reusing
function assignFingerColors(handIndex) {
  if (!fingerColors[handIndex]) {
    let fingerNames = Object.keys(FINGER_TIPS);
    const numFingers = fingerNames.length;
    
    // Collect all colors currently used across all hands
    const usedColors = new Set();
    for (let handIdx in fingerColors) {
      const handFingerColors = fingerColors[handIdx];
      for (let fingerName in handFingerColors) {
        usedColors.add(handFingerColors[fingerName]);
      }
    }
    
    // Find unused colors from the palette
    const unusedColors = COLOR_PALETTE.filter(color => !usedColors.has(color));
    
    // Determine which colors to use for this hand
    let colorsToUse = [];
    
    if (unusedColors.length >= numFingers) {
      // We have enough unused colors, use those (shuffled)
      colorsToUse = shuffleArray(unusedColors).slice(0, numFingers);
    } else {
      // Use all unused colors first, then fill the rest from the entire palette (shuffled)
      colorsToUse = [...unusedColors];
      const remainingNeeded = numFingers - unusedColors.length;
      const shuffledPalette = shuffleArray(COLOR_PALETTE);
      // Add colors from shuffled palette that we still need
      for (let i = 0; i < shuffledPalette.length && colorsToUse.length < numFingers; i++) {
        if (!colorsToUse.includes(shuffledPalette[i])) {
          colorsToUse.push(shuffledPalette[i]);
        }
      }
    }
    
    // Assign colors to fingers for this hand
    fingerColors[handIndex] = {};
    for (let i = 0; i < fingerNames.length; i++) {
      fingerColors[handIndex][fingerNames[i]] = colorsToUse[i];
    }
  }
}

function calculateCanvasSize() {
  const aspectRatio = 4 / 3; // 640/480
  let canvasWidth = windowWidth;
  let canvasHeight = windowHeight;
  
  // Calculate size maintaining aspect ratio
  if (canvasWidth / canvasHeight > aspectRatio) {
    // Window is wider than aspect ratio, fit to height
    canvasWidth = canvasHeight * aspectRatio;
  } else {
    // Window is taller than aspect ratio, fit to width
    canvasHeight = canvasWidth / aspectRatio;
  }
  
  return { width: canvasWidth, height: canvasHeight };
}

async function setup() {
  const { width, height } = calculateCanvasSize();
  createCanvas(width, height);
	frameRate(60)
  
  // Create graphics buffer for dots
  handsBuffer = createGraphics(width, height);
  
  // Initialize Paper.js on a hidden canvas for shape management (not rendering)
  const hiddenCanvas = document.createElement('canvas');
  hiddenCanvas.width = width;
  hiddenCanvas.height = height;
  hiddenCanvas.style.display = 'none'; // Hide the canvas
  document.body.appendChild(hiddenCanvas);
  
  // Setup Paper.js with the hidden canvas
  paper.setup(hiddenCanvas);
  paper.view.viewSize = new paper.Size(width, height);
  
  // Create video capture
  video = createCapture(VIDEO);
  video.size(640, 480);
  video.hide();
  
  // Load hand outline image for calibration
  handOutlineImg = loadImage('hand-outline.svg');
  
  // Initialize TensorFlow.js Hand Pose detector
  try {
    const model = handPoseDetection.SupportedModels.MediaPipeHands;
    const detectorConfig = {
      runtime: 'tfjs', // Use tfjs runtime instead of mediapipe (self-contained)
      modelType: 'full',
      maxHands: 2
    };
    detector = await handPoseDetection.createDetector(model, detectorConfig);
    console.log("Handpose detector ready!");
  } catch (error) {
    console.error("Error loading handpose detector:", error);
  }
  
  // Create debug controls container (hidden by default)
  const controlPanel = document.getElementById('control-panel');
  if (!controlPanel) {
    console.error('Control panel not found!');
    return;
  }
  
  const debugContainer = document.createElement('div');
  debugContainer.id = 'debug-controls';
  debugContainer.style.display = 'none'; // Hidden by default
  debugContainer.style.marginTop = '15px';
  debugContainer.style.paddingTop = '15px';
  debugContainer.style.borderTop = '1px solid rgba(255, 255, 255, 0.2)';
  
  // Add label at the top of debug controls
  const debugLabel = document.createElement('div');
  debugLabel.textContent = 'for debugging (d)';
  debugLabel.style.color = 'white';
  debugLabel.style.fontSize = '14px';
  debugLabel.style.fontWeight = '600';
  debugLabel.style.marginBottom = '15px';
  debugContainer.appendChild(debugLabel);
  
  // Append debug container to DOM first (but keep it hidden) so p5 elements can use it as parent
  // We'll move it to the end later
  controlPanel.appendChild(debugContainer);
  
  // Create p5 sliders with centralized configuration
  const config = SLIDER_CONFIG;
  
  // Stroke Weight slider (label first, then slider) - in debug container
  strokeWeightLabel = createP(config.strokeWeight.label + ': <span class="slider-value">' + config.strokeWeight.default + '</span>');
  strokeWeightLabel.parent('debug-controls');
  strokeWeightLabel.class('slider-label');
  strokeWeightSlider = createSlider(config.strokeWeight.min, config.strokeWeight.max, config.strokeWeight.default);
  strokeWeightSlider.parent('debug-controls');
  strokeWeightSlider.class('p5-slider');
  strokeWeightSlider.input(() => {
    strokeWeightLabel.html(config.strokeWeight.label + ': <span class="slider-value">' + strokeWeightSlider.value() + '</span>');
  });
  
  // Easing slider (label first, then slider) - in debug container
  easingLabel = createP(config.easing.label + ': <span class="slider-value">' + config.easing.default + '</span>' + (config.easing.suffix || ''));
  easingLabel.parent('debug-controls');
  easingLabel.class('slider-label');
  easingSlider = createSlider(config.easing.min, config.easing.max, config.easing.default);
  easingSlider.parent('debug-controls');
  easingSlider.class('p5-slider');
  easingSlider.input(() => {
    easingLabel.html(config.easing.label + ': <span class="slider-value">' + easingSlider.value() + '</span>' + (config.easing.suffix || ''));
  });
  
  // Skip Frames slider (label first, then slider) - in debug container
  skipFramesLabel = createP(config.skipFrames.label + ': <span class="slider-value">' + config.skipFrames.default + '</span>' + (config.skipFrames.suffix || ''));
  skipFramesLabel.parent('debug-controls');
  skipFramesLabel.class('slider-label');
  skipFramesSlider = createSlider(config.skipFrames.min, config.skipFrames.max, config.skipFrames.default);
  skipFramesSlider.parent('debug-controls');
  skipFramesSlider.class('p5-slider');
  skipFramesSlider.input(() => {
    skipFramesLabel.html(config.skipFrames.label + ': <span class="slider-value">' + skipFramesSlider.value() + '</span>' + (config.skipFrames.suffix || ''));
  });
  
  // Set up normalize hands checkbox (in main controls)
  let normalizeCheckbox = document.getElementById('normalize-hands');
  if (normalizeCheckbox) {
    // Initialize checkbox state to match default value
    normalizeCheckbox.checked = normalizeHands;
    normalizeCheckbox.addEventListener('change', (e) => {
      normalizeHands = e.target.checked;
    });
  }
  
  // Set up debug mode checkbox - move to debug container
  let debugCheckbox = document.getElementById('debug-mode');
  if (debugCheckbox) {
    // Move the label containing the debug checkbox to debug container
    const debugLabel = debugCheckbox.parentElement; // The <label> element
    if (debugLabel && debugLabel.tagName === 'LABEL') {
      debugContainer.appendChild(debugLabel);
    }
    // Initialize checkbox state
    debugCheckbox.checked = debugHandDetection;
    debugCheckbox.addEventListener('change', (e) => {
      debugHandDetection = e.target.checked;
    });
  }
  
  // Create and set up raw hand data checkbox in debug container
  const rawDataLabel = document.createElement('label');
  rawDataLabel.style.display = 'block';
  rawDataLabel.style.marginTop = '10px';
  rawDataLabel.style.color = 'white';
  rawDataLabel.style.fontSize = '14px';
  
  const rawDataCheckbox = document.createElement('input');
  rawDataCheckbox.type = 'checkbox';
  rawDataCheckbox.id = 'show-raw-hand-data';
  rawDataCheckbox.style.marginRight = '8px';
  
  rawDataLabel.appendChild(rawDataCheckbox);
  rawDataLabel.appendChild(document.createTextNode('Show Raw Hand Data'));
  
  rawDataCheckbox.addEventListener('change', (e) => {
    showRawHandData = e.target.checked;
  });
  
  debugContainer.appendChild(rawDataLabel);
  
  // Create and set up intersections checkbox in debug container
  const intersectionsLabel = document.createElement('label');
  intersectionsLabel.style.display = 'block';
  intersectionsLabel.style.marginTop = '10px';
  intersectionsLabel.style.color = 'white';
  intersectionsLabel.style.fontSize = '14px';
  
  const intersectionsCheckbox = document.createElement('input');
  intersectionsCheckbox.type = 'checkbox';
  intersectionsCheckbox.id = 'show-intersections';
  intersectionsCheckbox.checked = showIntersections; // Set to default value
  intersectionsCheckbox.style.marginRight = '8px';
  
  intersectionsLabel.appendChild(intersectionsCheckbox);
  intersectionsLabel.appendChild(document.createTextNode('Show Intersections'));
  
  intersectionsCheckbox.addEventListener('change', (e) => {
    showIntersections = e.target.checked;
  });
  
  debugContainer.appendChild(intersectionsLabel);
  
  // Create and set up enable draw hands checkbox in debug container
  const enableDrawHandsLabel = document.createElement('label');
  enableDrawHandsLabel.style.display = 'block';
  enableDrawHandsLabel.style.marginTop = '10px';
  enableDrawHandsLabel.style.color = 'white';
  enableDrawHandsLabel.style.fontSize = '14px';
  
  const enableDrawHandsCheckbox = document.createElement('input');
  enableDrawHandsCheckbox.type = 'checkbox';
  enableDrawHandsCheckbox.id = 'enable-draw-hands';
  enableDrawHandsCheckbox.checked = enableDrawHands; // Set to default value
  enableDrawHandsCheckbox.style.marginRight = '8px';
  
  enableDrawHandsLabel.appendChild(enableDrawHandsCheckbox);
  enableDrawHandsLabel.appendChild(document.createTextNode('Enable Draw Hands'));
  
  enableDrawHandsCheckbox.addEventListener('change', (e) => {
    enableDrawHands = e.target.checked;
  });
  
  debugContainer.appendChild(enableDrawHandsLabel);
  
  // Set up save PNG button with self-timer
  if (controlPanel) {
    // Create container for save controls
    const saveContainer = document.createElement('div');
    saveContainer.style.marginTop = '20px';
    saveContainer.style.display = 'flex';
    saveContainer.style.alignItems = 'center';
    saveContainer.style.gap = '10px';
    
    // Create label and input for self-timer delay
    const delayLabel = document.createElement('label');
    delayLabel.textContent = 'Self-timer delay:';
    delayLabel.style.color = 'white';
    delayLabel.style.fontSize = '14px';
    
    const delayInput = document.createElement('input');
    delayInput.type = 'number';
    delayInput.id = 'save-delay';
    delayInput.value = '3';
    delayInput.min = '0';
    delayInput.max = '10';
    delayInput.style.width = '50px';
    delayInput.style.padding = '5px';
    delayInput.style.borderRadius = '4px';
    delayInput.style.border = '1px solid rgba(255, 255, 255, 0.3)';
    delayInput.style.background = 'rgba(255, 255, 255, 0.1)';
    delayInput.style.color = 'white';
    
    // Create save button
    const saveButton = document.createElement('button');
    saveButton.textContent = 'Save Image';
    saveButton.id = 'save-png-button';
    saveButton.style.padding = '8px 16px';
    saveButton.style.borderRadius = '4px';
    saveButton.style.border = 'none';
    saveButton.style.background = 'white';
    saveButton.style.color = '#1a1a1a';
    saveButton.style.cursor = 'pointer';
    saveButton.style.fontSize = '14px';
    saveButton.style.fontWeight = '600';
    
    // Add event listener for save button
    saveButton.addEventListener('click', () => {
      const delayValue = parseInt(delayInput.value);
      const delay = isNaN(delayValue) ? 3 : delayValue;
      saveCountdownDelay = delay;
      
      // If delay is 0, save immediately
      if (delay === 0) {
        saveCanvas('hand-tracking', 'png');
      } else {
        saveCountdown = delay;
        saveCountdownStartTime = millis();
      }
    });
    
    // Assemble the controls
    saveContainer.appendChild(delayLabel);
    saveContainer.appendChild(delayInput);
    saveContainer.appendChild(saveButton);
    controlPanel.appendChild(saveContainer);
  }
  
  // Move debug container to the end (appendChild will move it if already in DOM)
  if (controlPanel && debugContainer) {
    controlPanel.appendChild(debugContainer);
  }
}

function windowResized() {
  const { width: newWidth, height: newHeight } = calculateCanvasSize();
  
  // Preserve the current dots buffer content
  let oldBuffer = handsBuffer.get();
  
  resizeCanvas(newWidth, newHeight);
  
  // Create new buffer and copy old content, scaling it to fit
  handsBuffer = createGraphics(newWidth, newHeight);
  handsBuffer.image(oldBuffer, 0, 0, newWidth, newHeight);
  
  // Update Paper.js hidden canvas and view size
  if (paper.view && paper.view.element) {
    paper.view.element.width = newWidth;
    paper.view.element.height = newHeight;
    paper.view.viewSize = new paper.Size(newWidth, newHeight);
  }
}

function keyPressed() {
  // Toggle debug controls visibility with 'd' key
  if (key === 'd' || key === 'D') {
    // Toggle debugMode global bool (separate from debug hand detection)
    debugMode = !debugMode;
    
    // Toggle debug controls visibility
    const debugContainer = document.getElementById('debug-controls');
    if (debugContainer) {
      const isVisible = debugContainer.style.display !== 'none';
      debugContainer.style.display = isVisible ? 'none' : 'block';
    }
  }
  
  // Toggle show video with 'v' key
  if (key === 'v' || key === 'V') {
    let showVideoCheckbox = document.getElementById('show-video');
    if (showVideoCheckbox) {
      showVideoCheckbox.checked = !showVideoCheckbox.checked;
    }
  }
}

function draw() {
  // Clear the canvas each frame (this clears the video)
  background(255);
	handsBuffer.blendMode(MULTIPLY);
  
  // Manual hand detection with frame skipping (non-blocking)
  if (detector && video && video.loadedmetadata && !isDetecting) {
    const skipPercent = skipFramesSlider ? parseFloat(skipFramesSlider.value()) : 0;
    const shouldSkip = skipPercent > 0 && Math.random() * 100 < skipPercent;
    
    if (1) {
      isDetecting = true;
      // Capture the current video frame to synchronize with hand detection
      // Store it in a local variable to use when detection completes
      const frameAtDetectionStart = video && video.loadedmetadata ? video.get() : null;
      // Run detection asynchronously without blocking draw loop
      detector.estimateHands(video.elt, {
        flipHorizontal: false
      }).then(predictions => {
        // Convert TensorFlow.js MediaPipe Hands format to ml5-like format
        const newHands = predictions.map(prediction => {
          // MediaPipe Hands returns keypoints as an array of {x, y, z, name}
          // We need to convert to array of [x, y, z] for 21 landmarks
          const landmarks = [];
          const keypoints = prediction.keypoints;
          
          // MediaPipe Hands has 21 keypoints in standard order
          // The keypoints array should already be in the correct order (0-20)
          if (keypoints && keypoints.length >= 21) {
            for (let i = 0; i < 21; i++) {
              const kp = keypoints[i];
              landmarks.push([
                kp.x,
                kp.y,
                kp.z || 0
              ]);
            }
          } else {
            // Fallback: create empty landmarks if format is unexpected
            for (let i = 0; i < 21; i++) {
              landmarks.push([0, 0, 0]);
            }
          }
          
          return {
            landmarks: landmarks,
            handInViewConfidence: prediction.score || 1.0
          };
        });
        
        // If we had skipped frames, replace them with interpolated values
        if (skippedFramesCount > 0) {
          const interpolatedFrames = [];
          
          if (lastDetectedHands.length > 0 && newHands.length > 0) {
            // Interpolate between last detection and new detection
            for (let i = 1; i <= skippedFramesCount; i++) {
              const t = i / (skippedFramesCount + 1); // Interpolation factor
              const interpolatedHands = interpolateHands(lastDetectedHands, newHands, t);
              interpolatedFrames.push(interpolatedHands);
            }
          } else if (lastDetectedHands.length > 0) {
            // New detection has no hands, fill with last detected hands
            for (let i = 1; i <= skippedFramesCount; i++) {
              interpolatedFrames.push(JSON.parse(JSON.stringify(lastDetectedHands)));
            }
          } else if (newHands.length > 0) {
            // No previous detection, fill with new hands
            for (let i = 1; i <= skippedFramesCount; i++) {
              interpolatedFrames.push(JSON.parse(JSON.stringify(newHands)));
            }
          } else {
            // Both empty, fill with empty
            for (let i = 1; i <= skippedFramesCount; i++) {
              interpolatedFrames.push([]);
            }
          }
          
          // Replace the last skippedFramesCount frames with interpolated ones
          replaceLastFramesInBuffer(skippedFramesCount, interpolatedFrames);
        }
        
        // Add the new detection to buffer
        addToHandBuffer(newHands);
        
        // Update the captured video frame to match this hand detection
        if (frameAtDetectionStart) {
          capturedVideoFrame = frameAtDetectionStart;
        }
        
        // Update state
        hands = newHands;
        lastDetectedHands = JSON.parse(JSON.stringify(newHands)); // Deep copy
        skippedFramesCount = 0;
        isDetecting = false;
      }).catch(error => {
        console.error("Error detecting hands:", error);
        // On error, reuse previous hands data
        skippedFramesCount++;
        addToHandBuffer(hands);
        isDetecting = false;
      });
    } else {
      // Skip this frame - increment counter, will interpolate when we get next detection
      skippedFramesCount++;
      // Don't add to buffer yet - we'll add interpolated frames when we get the next detection
      // But we still need to maintain buffer timing, so add placeholder (will be replaced)
      // Actually, we need to add something to maintain the frame delay, so add current hands
      // The interpolated frames will be added before the next detection
      addToHandBuffer(hands);
    }
  }
  
  // Check if video should be shown
  let showVideoCheckbox = document.getElementById('show-video');
  let showVideo = showVideoCheckbox ? showVideoCheckbox.checked : false;
  
  if (showVideo) {
    // Mirror the video by flipping horizontally
    push();
    translate(width, 0);
    scale(-1, 1);
    
    // Draw the captured video frame (synchronized with hand data) or live video if not captured yet
    const videoToShow = capturedVideoFrame || video;
    // Draw the video at 30% opacity (255 * 0.3 = 76.5)
    tint(255, 255, 255, 76.5);
    image(videoToShow, 0, 0, width, height);
    noTint(); // Reset tint
    pop();
  }
  
  // Clear the buffer each frame
  handsBuffer.clear();
  
  // Draw lines at each fingertip on the graphics buffer (only if enabled)
  if (enableDrawHands) {
    drawHands();
  }
  // Update lastFrameTime after drawHands so Kalman filters use correct dt next frame
  lastFrameTime = performance.now();
  
  // Display the dots buffer on the main canvas, mirrored to match the video
  push();
  translate(width, 0);
  scale(-1, 1);
  image(handsBuffer, 0, 0);
  pop();
  
  // Draw debug information if enabled
  if (debugHandDetection) {
    drawDebugInfo();
    drawRawScaleDebug();
    drawFrameBufferDebug();
  }
  
  // Draw raw hand data if enabled
  if (showRawHandData) {
    drawRawHandData();
  }
  
  // Draw framerate graph only in debug mode
  if (debugMode) {
    drawFramerate();
  }
  
  // Always draw real-time hand detection indicator
  drawRealTimeHandIndicator();
  
  // Draw calibration message if needed
  drawCalibrationMessage();
  
  // Handle save countdown
  if (saveCountdown >= 0) {
    const elapsed = (millis() - saveCountdownStartTime) / 1000; // Convert to seconds
    const remaining = Math.ceil(saveCountdownDelay - elapsed);
    
    if (remaining > 0) {
      // Display countdown in bottom left
      push();
      fill(0); // Black
      noStroke();
      textAlign(LEFT, BOTTOM);
      textSize(200);
      text(remaining.toString(), 20, height - 20);
      pop();
      
      // Update countdown
      saveCountdown = remaining;
    } else {
      // Countdown finished - save PNG (countdown is 0, so it won't be visible)
      saveCountdown = -1; // Reset countdown
      saveCanvas('hand-tracking', 'png');
    }
  }
}

function drawRawScaleDebug() {
  // Get buffered hands to find hand position
  let bufferedHands = getBufferedHands();
  
  if (bufferedHands.length === 0) {
    return; // No hand to position next to
  }
  
  // Scale factors to convert from video space (640x480) to canvas space
  const scaleX = width / 640;
  const scaleY = height / 480;
  
  // Calculate normalization offset if enabled
  const normalizeResult = calculateNormalizeOffset(bufferedHands, scaleX, scaleY);
  const normalizeOffsetX = normalizeResult.offsetX;
  const normalizeOffsetY = normalizeResult.offsetY;
  bufferedHands = normalizeResult.hands;
  
  // Get wrist position (landmark 0) from first hand
  const landmarks = bufferedHands[0].landmarks;
  const wrist = landmarks[0];
  const rawScale = getRawHandScale(0); // Use first hand's raw scale
  
  // Convert to canvas coordinates and account for mirroring
  // The display is mirrored, so we need to mirror the x coordinate
  const wristX = width - (wrist[0] * scaleX + normalizeOffsetX); // Mirror x coordinate
  const wristY = wrist[1] * scaleY + normalizeOffsetY;
  
  // Position text to the right of the wrist
  const offsetX = 30; // Offset to the right
  const x = wristX + offsetX;
  const y = wristY;
  
  // Draw background rectangle
  push();
  fill(0, 0, 0, 180);
  noStroke();
  textAlign(LEFT, CENTER);
  textSize(14);
  
  const label = "Raw Scale:";
  const value = rawScale.toFixed(1);
  
  // Calculate text width for background
  const textW = textWidth(label + " " + value);
  const textH = textAscent() + textDescent();
  const bgHeight = textH + 8;
  const bgWidth = textW + 16;
  
  rect(x - 8, y - bgHeight / 2, bgWidth, bgHeight, 4);
  
  // Draw text
  fill(255);
  text(label + " " + value, x, y);
  
  pop();
}

function drawFrameBufferDebug() {
  const info = frameBufferDebugInfo;
  
  // Position in top left with padding
  const padding = 20;
  const x = padding;
  let y = padding;
  
  // Draw background rectangle
  push();
  fill(0, 0, 0, 200);
  noStroke();
  textAlign(LEFT, TOP);
  textSize(12);
  
  // Build debug text
  const lines = [
    "Frame Buffer Debug:",
    `Buffer Size: ${info.bufferSize}`,
    `Target Index: ${info.targetIndex >= 0 ? info.targetIndex : 'N/A'}`,
    `Target Has Data: ${info.targetFrameHasData ? 'Yes' : 'No'}`,
    `Hands Returned: ${info.handsReturned}`
  ];
  
  // Add interpolation info if used
  if (info.interpolationUsed) {
    lines.push(`Interpolation: Yes (t=${info.interpolationFactor.toFixed(2)})`);
    if (info.beforeIndex >= 0) {
      lines.push(`Before Index: ${info.beforeIndex} (gap: ${info.gapBefore})`);
    }
    if (info.afterIndex >= 0) {
      lines.push(`After Index: ${info.afterIndex} (gap: ${info.gapAfter})`);
    }
  } else if (!info.targetFrameHasData && info.bufferSize >= handBufferFrames + 1) {
    // Missing frame but no interpolation
    if (info.beforeIndex >= 0) {
      lines.push(`Before Index: ${info.beforeIndex} (gap: ${info.gapBefore})`);
    } else {
      lines.push(`Before Index: None`);
    }
    if (info.afterIndex >= 0) {
      lines.push(`After Index: ${info.afterIndex} (gap: ${info.gapAfter})`);
    } else {
      lines.push(`After Index: None`);
    }
    if (info.beforeIndex < 0 && info.afterIndex < 0) {
      lines.push(`Status: No data found`);
    } else {
      lines.push(`Status: Gap too large or invalid`);
    }
  }
  
  // Calculate dimensions for background
  const textH = textAscent() + textDescent();
  const lineHeight = textH * 1.2;
  const bgHeight = lines.length * lineHeight + 16;
  let maxWidth = 0;
  for (let line of lines) {
    const w = textWidth(line);
    if (w > maxWidth) maxWidth = w;
  }
  const bgWidth = maxWidth + 20;
  
  // Draw background
  rect(x, y, bgWidth, bgHeight, 4);
  
  // Draw text
  fill(255);
  y += 12;
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    // Highlight important lines
    if (line.includes("Interpolation:") || line.includes("Status:")) {
      fill(255, 200, 0); // Yellow for important info
    } else if (line.includes("Target Has Data: No")) {
      fill(255, 100, 100); // Red for missing data
    } else {
      fill(255);
    }
    text(line, x + 10, y);
    y += lineHeight;
  }
  
  pop();
}

function drawRawHandData() {
  // Use the latest hands array (raw detection data, not buffered)
  const rawHands = hands;
  
  if (rawHands.length === 0) {
    return; // No hands to draw
  }
  
  // Scale factors to convert from video space (640x480) to canvas space
  const scaleX = width / 640;
  const scaleY = height / 480;
  
  // Draw on main canvas, mirrored to match video
  push();
  translate(width, 0);
  scale(-1, 1);
  
  // Draw each hand's landmarks as points
  for (let i = 0; i < rawHands.length; i++) {
    const hand = rawHands[i];
    
    if (!hand.landmarks || hand.landmarks.length === 0) {
      continue;
    }
    
    // Use different colors for different hands
    const handColors = [
      [100, 255, 100], // Light green for hand 1
      [100, 200, 255]  // Light blue for hand 2
    ];
    const handColor = handColors[i % handColors.length];
    
    // Draw all landmarks as points
    for (let j = 0; j < hand.landmarks.length; j++) {
      const landmark = hand.landmarks[j];
      
      if (!landmark || landmark.length < 2) {
        continue;
      }
      
      // Convert from video coordinates to canvas coordinates
      const x = landmark[0] * scaleX;
      const y = landmark[1] * scaleY;
      
      // Draw point
      fill(handColor[0], handColor[1], handColor[2], 200);
      stroke(255, 255, 255, 150);
      strokeWeight(1);
      circle(x, y, 8);
      
      // Draw landmark index number
      push();
      fill(255, 255, 255, 255);
      noStroke();
      textAlign(CENTER, CENTER);
      textSize(8);
      text(j, x, y);
      pop();
    }
  }
  
  pop();
}

function drawFramerate() {
  const fps = frameRate();
  
  // Add current FPS to history
  fpsHistory.push(fps);
  if (fpsHistory.length > fpsHistoryMaxLength) {
    fpsHistory.shift(); // Remove oldest value
  }
  
  // Position in bottom right with padding
  const padding = 20;
  const graphWidth = 200;
  const graphHeight = 60;
  const graphX = width - graphWidth - padding;
  const graphY = height - graphHeight - padding;
  
  // Draw background rectangle
  push();
  fill(0, 0, 0, 200);
  noStroke();
  rect(graphX, graphY, graphWidth, graphHeight, 4);
  
  // Use fixed Y-axis range for consistent scaling
  const minFps = 0;
  const maxFps = 60; // Fixed max at 60 FPS
  const fpsRange = maxFps - minFps;
  
  // Draw grid lines
  stroke(255, 255, 255, 30);
  strokeWeight(1);
  const gridLines = 3;
  for (let i = 0; i <= gridLines; i++) {
    const y = graphY + (graphHeight / gridLines) * i;
    line(graphX, y, graphX + graphWidth, y);
  }
  
  // Draw FPS line graph
  if (fpsHistory.length > 1) {
    noFill();
    stroke(100, 255, 100); // Green color for FPS line
    strokeWeight(2);
    beginShape();
    
    for (let i = 0; i < fpsHistory.length; i++) {
      const fpsValue = Math.min(maxFps, Math.max(minFps, fpsHistory[i])); // Clamp to range
      const x = graphX + (graphWidth / (fpsHistory.length - 1)) * i;
      // Map FPS value to graph height (invert Y so higher FPS is at top)
      const normalizedFps = (fpsValue - minFps) / fpsRange;
      const y = graphY + graphHeight - (normalizedFps * graphHeight);
      vertex(x, y);
    }
    
    endShape();
    
    // Draw current FPS point
    fill(100, 255, 100);
    noStroke();
    const lastX = graphX + graphWidth;
    const clampedFps = Math.min(maxFps, Math.max(minFps, fps)); // Clamp to range
    const lastNormalizedFps = (clampedFps - minFps) / fpsRange;
    const lastY = graphY + graphHeight - (lastNormalizedFps * graphHeight);
    circle(lastX, lastY, 4);
  }
  
  // Draw FPS text label
  textAlign(RIGHT, BOTTOM);
  textSize(12);
  fill(255);
  noStroke();
  const label = "FPS:";
  const value = fps.toFixed(1);
  text(label + " " + value, graphX + graphWidth - 5, graphY + graphHeight - 5);
  
  // Draw min/max FPS labels (always show fixed range)
  textAlign(LEFT, TOP);
  textSize(9);
  fill(200, 200, 200, 150);
  text(minFps.toFixed(0), graphX + 5, graphY + graphHeight - 12);
  textAlign(LEFT, BOTTOM);
  text(maxFps.toFixed(0), graphX + 5, graphY + 12);
  
  pop();
}

function drawRealTimeHandIndicator() {
  // Check if real-time hand data (not buffered) has no hands
  const noHandDetected = hands.length === 0;
  
  if (noHandDetected) {
    // Position beneath the top left debug info area
    const padding = 20;
    const x = padding;
    
    // Estimate debug info height (approximately 5-7 lines * lineHeight + padding)
    // This positions it below where the debug info would be
    const estimatedDebugHeight = 150; // Approximate height of debug info box
    const y = padding + estimatedDebugHeight + 15; // 15px spacing below debug info
    
    // Draw red dot
    push();
    fill(255, 0, 0); // Red
    noStroke();
    circle(x + 10, y, 8); // 8px diameter dot
    pop();
  }
}

function drawCalibrationMessage() {
  // Only check hand 0's calibration status (calibration applies to all hands)
  const hand0State = getCalibrationState(0);
  
  // If calibrated, don't show message
  if (hand0State.isCalibrated) {
    return;
  }
  
  // Position message in center of screen
  const x = width / 2;
  const y = height / 2;
  
  push();
  textAlign(CENTER, CENTER);
  textSize(24);
  
  // Draw background rectangle
  const message = "Hold your hand flat, parallel to the screen to calibrate";
  const textW = textWidth(message);
  const textH = textAscent() + textDescent();
  const bgPadding = 20;
  
  // Calculate dimensions including hand outline
  const handOutlineSize = 200; // Size for hand outline
  const spacing = 20; // Space between hand outline and text
  const bgWidth = Math.max(textW, handOutlineSize) + bgPadding * 2;
  const bgHeight = textH + handOutlineSize + spacing + bgPadding * 2;
  
  fill(255, 255, 255, 230); // Semi-transparent white
  noStroke();
  rect(x - bgWidth / 2, y - bgHeight / 2, bgWidth, bgHeight, 8);
  
  // Draw hand outline if loaded
  if (handOutlineImg && handOutlineImg.width > 0) {
    const handY = y - bgHeight / 2 + bgPadding + handOutlineSize / 2;
    imageMode(CENTER);
    image(handOutlineImg, x, handY, handOutlineSize, handOutlineSize);
    noTint();
  }
  
  // Draw text below hand outline
  const textY = y - bgHeight / 2 + bgPadding + handOutlineSize + spacing + textH / 2;
  fill(90, 90, 90); // White text
  text(message, x, textY);
  
  // If calibrating, show progress
  if (hand0State.isCalibrating) {
    const bufferSize = hand0State.stabilityBuffer.length;
    const targetSize = hand0State.stabilityBufferSize;
    const progress = Math.min(100, (bufferSize / targetSize) * 100);
    
    textSize(16);
    const progressText = `Calibrating... ${Math.round(progress)}%`;
    const progressY = y + bgHeight / 2 + 30; // Moved down further
    
    fill(0, 0, 0); // Black text
    text(progressText, x, progressY);
  }
  
  pop();
}

// Helper function to export Paper.js circle to p5
function exportPaperCircleToP5(circleShape, colorObj, buffer) {
  const center = circleShape.position;
  const radius = circleShape.bounds.width / 2;
  buffer.fill(red(colorObj), green(colorObj), blue(colorObj));
  buffer.noStroke();
  buffer.circle(center.x, center.y, radius * 2); // p5 circle uses diameter
}

// Helper function to export Paper.js rectangle to p5
function exportPaperRectangleToP5(rectShape, colorObj, buffer, storedWidth, storedHeight) {
  const bounds = rectShape.bounds;
  const center = bounds.center;
  const angle = rectShape.rotation * (Math.PI / 180); // Convert degrees to radians for p5
  // Use stored dimensions instead of bounds (bounds are AABB after rotation)
  const rectHeight = storedHeight || bounds.height;
  const rectWidth = storedWidth || bounds.width;
  
  buffer.push();
  buffer.translate(center.x, center.y);
  buffer.rotate(angle);
  buffer.fill(red(colorObj), green(colorObj), blue(colorObj));
  buffer.noStroke();
  buffer.rectMode(CENTER);
  buffer.rect(0, 0, rectHeight, rectWidth);
  buffer.rectMode(CORNER);
  buffer.pop();
}

// Helper function to export Paper.js bezier path to p5
function exportPaperBezierToP5(pathShape, colorObj, strokeWeight, buffer) {
  const segments = pathShape.segments;
  if (segments.length < 2) return;
  
  buffer.noFill();
  buffer.strokeCap(SQUARE);
  buffer.stroke(red(colorObj), green(colorObj), blue(colorObj));
  buffer.strokeWeight(strokeWeight);
  
  // Convert Paper.js path segments to p5 bezier curves
  for (let i = 0; i < segments.length - 1; i++) {
    const seg1 = segments[i];
    const seg2 = segments[i + 1];
    
    const x1 = seg1.point.x;
    const y1 = seg1.point.y;
    const x2 = seg1.point.x + seg1.handleOut.x;
    const y2 = seg1.point.y + seg1.handleOut.y;
    const x3 = seg2.point.x + seg2.handleIn.x;
    const y3 = seg2.point.y + seg2.handleIn.y;
    const x4 = seg2.point.x;
    const y4 = seg2.point.y;
    
    buffer.bezier(x1, y1, x2, y2, x3, y3, x4, y4);
  }
}

// Helper function to convert a bezier path with stroke to a filled outline shape
function bezierPathToOutline(path, strokeWidth) {
  if (!path || !path.segments || path.segments.length < 2) return null;
  
  // Create an outline by offsetting the path on both sides
  // We'll create a closed shape that represents the stroke as a filled area
  
  const halfWidth = strokeWidth / 2;
  // Increase sample rate for smoother, higher-resolution outlines
  // Calculate based on path length to maintain consistent quality
  const pathLength = path.length;
  const samplesPerUnit = 1; // Sample points per unit of path length
  const numSamples = Math.max(50, Math.ceil(pathLength * samplesPerUnit)); // Minimum 50 samples, scale with path length
  
  // Sample points along the path with their normals
  const points = [];
  const normals = [];
  
  for (let i = 0; i <= numSamples; i++) {
    const offset = i / numSamples;
    try {
      const location = path.getLocationAt(offset * path.length);
      if (location && location.point) {
        const point = location.point;
        let tangent = location.tangent;
        
        // Normalize tangent
        if (tangent && tangent.length > 0) {
          tangent = tangent.normalize();
          // Normal is perpendicular to tangent (rotate 90 degrees counterclockwise)
          const normal = new paper.Point(-tangent.y, tangent.x);
          points.push(point);
          normals.push(normal);
        }
      }
    } catch (e) {
      // Skip invalid locations
      continue;
    }
  }
  
  // If we didn't get enough points, return null
  if (points.length < 2) return null;
  
  // Create outline path
  const outlinePath = new paper.Path();
  
  // Top side (offset in normal direction) - forward along path
  for (let i = 0; i < points.length; i++) {
    const offsetPoint = points[i].add(normals[i].multiply(halfWidth));
    outlinePath.add(new paper.Segment(offsetPoint));
  }
  
  // Bottom side (offset in opposite normal direction) - backward along path
  for (let i = points.length - 1; i >= 0; i--) {
    const offsetPoint = points[i].add(normals[i].multiply(-halfWidth));
    outlinePath.add(new paper.Segment(offsetPoint));
  }
  
  outlinePath.closed = true;
  return outlinePath;
}

// Helper function to convert Paper.js shape to path for boolean operations
function shapeToPath(shape, strokeWidth) {
  if (!shape) return null;
  
  // If it's a bezier path, convert it to a filled outline first
  if (shape instanceof paper.Path && strokeWidth) {
    const outline = bezierPathToOutline(shape, strokeWidth);
    if (outline) return outline;
    // If outline creation failed, fall through to return the path as-is
  }
  
  // If already a Path (and not a bezier that needs conversion), return it
  if (shape instanceof paper.Path) {
    return shape;
  }
  
  // If it's a Shape (Circle, Rectangle), convert to Path
  if (shape instanceof paper.Shape && typeof shape.toPath === 'function') {
    return shape.toPath();
  }
  
  // Try to get path property if it exists
  if (shape.path && shape.path instanceof paper.Path) {
    return shape.path;
  }
  
  return null;
}

// Helper function to export Paper.js path (from intersection) to p5 with specified fill color
function exportPaperPathToP5(pathShape, buffer, fillColor) {
  if (!pathShape || !pathShape.segments || pathShape.segments.length < 2) return;
  
  // Use provided color or default to black
  const fillColorHex = fillColor || '#000000';
  const c = color(fillColorHex);
  buffer.fill(red(c), green(c), blue(c));
  buffer.noStroke();
  
  // Convert Paper.js path to p5 shape
  // Use bezierVertex for curves if handles exist, otherwise use regular vertex
  buffer.beginShape();
  
  const segments = pathShape.segments;
  const isClosed = pathShape.closed;
  
  // Start with first vertex
  buffer.vertex(segments[0].point.x, segments[0].point.y);
  
  // Process segments to add curves or vertices
  for (let i = 0; i < segments.length; i++) {
    const seg = segments[i];
    const nextIndex = isClosed ? (i + 1) % segments.length : i + 1;
    
    // Skip if we've reached the end (for open paths)
    if (nextIndex >= segments.length) break;
    
    const nextSeg = segments[nextIndex];
    
    // Check if this segment has curve handles
    const hasCurve = seg.handleOut && (Math.abs(seg.handleOut.x) > 0.001 || Math.abs(seg.handleOut.y) > 0.001) &&
                     nextSeg.handleIn && (Math.abs(nextSeg.handleIn.x) > 0.001 || Math.abs(nextSeg.handleIn.y) > 0.001);
    
    if (hasCurve) {
      // Use bezier vertex for curves
      // Control point 1: current point + handleOut
      const cp1x = seg.point.x + seg.handleOut.x;
      const cp1y = seg.point.y + seg.handleOut.y;
      // Control point 2: next point + handleIn
      const cp2x = nextSeg.point.x + nextSeg.handleIn.x;
      const cp2y = nextSeg.point.y + nextSeg.handleIn.y;
      // End point: next point
      const endx = nextSeg.point.x;
      const endy = nextSeg.point.y;
      buffer.bezierVertex(cp1x, cp1y, cp2x, cp2y, endx, endy);
    } else {
      // Regular vertex
      buffer.vertex(nextSeg.point.x, nextSeg.point.y);
    }
  }
  
  if (pathShape.closed) {
    buffer.endShape(CLOSE);
  } else {
    buffer.endShape();
  }
}

// Helper function to calculate normalization offset
function calculateNormalizeOffset(bufferedHands, scaleX, scaleY) {
  if (!normalizeHands || bufferedHands.length === 0) {
    return { offsetX: 0, offsetY: 0, hands: bufferedHands };
  }
  
  // Create a copy of hands with modified landmarks for normalization
  const normalizedHands = [];
  
  // For 2 hands, determine left vs right based on X position
  // Since video is mirrored when displayed: higher X in video space = right hand (appears on right after mirroring)
  let handPositions = [];
  if (bufferedHands.length === 2) {
    for (let i = 0; i < bufferedHands.length; i++) {
      const hand = bufferedHands[i];
      const landmarks = hand.landmarks;
      
      // Calculate average X position
      let sumX = 0;
      for (let j = 0; j < landmarks.length; j++) {
        sumX += landmarks[j][0];
      }
      const avgX = sumX / landmarks.length;
      
      handPositions.push({ index: i, avgX: avgX });
    }
    
    // Sort by X position: higher X = right hand, lower X = left hand
    handPositions.sort((a, b) => b.avgX - a.avgX);
  }
  
  for (let i = 0; i < bufferedHands.length; i++) {
    const hand = bufferedHands[i];
    const landmarks = hand.landmarks;
    
    // Calculate average position of all landmarks for this hand (center point)
    let sumX = 0;
    let sumY = 0;
    
    for (let j = 0; j < landmarks.length; j++) {
      sumX += landmarks[j][0];
      sumY += landmarks[j][1];
    }
    
    const avgX = sumX / landmarks.length;
    const avgY = sumY / landmarks.length;
    
    // Calculate current raw scale for this hand
    const currentRawScale = computeHandScale(landmarks, i);
    
    // Calculate scale factor to normalize raw scale to 120
    const targetRawScale = 100;
    let scaleFactor = 1.0;
    if (currentRawScale > 0) {
      scaleFactor = targetRawScale / currentRawScale;
    }
    
    // First, scale landmarks around the center point to normalize size
    const scaledLandmarks = landmarks.map(landmark => {
      // Translate to center, scale, then translate back
      const relativeX = landmark[0] - avgX;
      const relativeY = landmark[1] - avgY;
      return [
        avgX + relativeX * scaleFactor,
        avgY + relativeY * scaleFactor,
        landmark[2] || 0
      ];
    });
    
    // Recalculate average position after scaling (should be same, but recalculate for clarity)
    let scaledSumX = 0;
    let scaledSumY = 0;
    for (let j = 0; j < scaledLandmarks.length; j++) {
      scaledSumX += scaledLandmarks[j][0];
      scaledSumY += scaledLandmarks[j][1];
    }
    const scaledAvgX = scaledSumX / scaledLandmarks.length;
    const scaledAvgY = scaledSumY / scaledLandmarks.length;
    
    // Convert to canvas coordinates
    const avgCanvasX = scaledAvgX * scaleX;
    const avgCanvasY = scaledAvgY * scaleY;
    
    // Determine target position based on number of hands
    let targetX, targetY;
    
    if (bufferedHands.length === 1) {
      // Single hand: center it
      targetX = width / 2;
      targetY = height / 2;
    } else {
      // Two hands: vertically centered, horizontally at 1/3 and 2/3
      targetY = height / 2; // Both vertically centered
      
      // Find this hand's position in the sorted array
      const positionIndex = handPositions.findIndex(p => p.index === i);
      if (positionIndex === 0) {
        // Right hand (higher X in video space) goes to right side (2/3 width)
        targetX = (width * 2) / 3;
      } else {
        // Left hand (lower X in video space) goes to left side (1/3 width)
        targetX = width / 3;
      }
    }
    
    // Calculate offset for this hand
    const offsetX = targetX - avgCanvasX;
    const offsetY = targetY - avgCanvasY;
    
    // Create a deep copy of landmarks with both scale and offset applied
    const normalizedLandmarks = scaledLandmarks.map(landmark => [
      landmark[0] + offsetX / scaleX, // Apply offset in video space
      landmark[1] + offsetY / scaleY,
      landmark[2] || 0
    ]);
    
    // Create normalized hand object
    normalizedHands.push({
      landmarks: normalizedLandmarks,
      handInViewConfidence: hand.handInViewConfidence
    });
  }
  
  // Return zero offsets since we've already applied them to the landmarks
  return { offsetX: 0, offsetY: 0, hands: normalizedHands };
}

function drawHands() {
  // Scale factors to convert from video space (640x480) to canvas space
  const scaleX = width / 640;
  const scaleY = height / 480;
  
  // Get buffered hands (delayed by handBufferFrames)
  let bufferedHands = getBufferedHands();
  
  // Calculate normalization offset if enabled
  const normalizeResult = calculateNormalizeOffset(bufferedHands, scaleX, scaleY);
  const normalizeOffsetX = normalizeResult.offsetX;
  const normalizeOffsetY = normalizeResult.offsetY;
  bufferedHands = normalizeResult.hands;
  
  // Calibration logic - only calibrate first hand (hand 0), use for all hands
  const hand0State = getCalibrationState(0);
  if (bufferedHands.length > 0) {
    if (!hand0State.isCalibrated) {
      if (!hand0State.isCalibrating) {
        hand0State.isCalibrating = true;
        hand0State.stabilityBuffer = []; // Reset stability buffer
      }
      
      // Try to calibrate first hand only
      const calibrated = calibrateHandScale(bufferedHands[0].landmarks, 0);
      if (calibrated) {
        console.log("Hand scale calibrated successfully! (using for all hands)");
      }
    }
  } else {
    // No hand detected - reset calibration buffer if calibrating
    if (hand0State.isCalibrating && !hand0State.isCalibrated) {
      hand0State.stabilityBuffer = [];
    }
  }
  
  // Update hand closeness system for each detected hand
  for (let i = 0; i < bufferedHands.length; i++) {
    // (landmarks are in video space, which is what we want for scale calculation)
    updateHandCloseness(bufferedHands[i].landmarks, i);
  }
  
  // Calculate hand orientation for each detected hand (filtered with One-Euro Filter)
  for (let hi = 0; hi < bufferedHands.length; hi++) {
    const landmarks = bufferedHands[hi].landmarks;
    const wrist = landmarks[0]; // Node 0: wrist
    const middleMCP = landmarks[9]; // Node 9: middle MCP
    // Negate dx to account for horizontal mirroring of video display
    const dx = -(middleMCP[0] - wrist[0]);
    const dy = middleMCP[1] - wrist[1];
    const rawAngle = atan2(dy, dx); // radians

    // Initialize One-Euro Filter for this hand if needed
    if (!orientationFilters[hi]) {
      orientationFilters[hi] = new OneEuroFilter(0.8, 0.007, 1.0);
    }

    const filteredAngle = orientationFilters[hi].filter(rawAngle, performance.now());

    // For backward compatibility, set the global handOrientation from hand 0
    if (hi === 0) {
      rawHandOrientation = degrees(rawAngle);
      handOrientation = degrees(filteredAngle);
    }
  }
  
  // Calculate finger spread for each hand (average inter-fingertip distance, normalized)
  for (let hi = 0; hi < bufferedHands.length; hi++) {
    const lm = bufferedHands[hi].landmarks;
    const indexTip = lm[8];
    const middleTip = lm[12];
    const ringTip = lm[16];
    const pinkyTip = lm[20];
    const rawSpread = (dist2D(indexTip, middleTip) + dist2D(middleTip, ringTip) + dist2D(ringTip, pinkyTip)) / 3;
    // Normalize by hand scale (wrist to middle fingertip distance)
    const handScale = dist2D(lm[0], lm[12]);
    fingerSpread[hi] = handScale > 0 ? Math.min(1, rawSpread / (handScale * 0.4)) : 0;
  }

  // Decay closeness for hands that are no longer detected
  for (let handIndex in handClosenessState) {
    const handIdx = parseInt(handIndex);
    if (handIdx >= bufferedHands.length) {
      updateHandClosenessNoHand(handIdx);
    }
  }
  
  for (let i = 0; i < bufferedHands.length; i++) {
    let hand = bufferedHands[i];
    let landmarks = hand.landmarks;
    
    // Assign colors to fingers for this hand if not already assigned
    assignFingerColors(i);
    
    // Initialize positions for this hand if not exists
    if (!lerpedPositions[i]) {
      lerpedPositions[i] = {};
    }
    if (!previousPositions[i]) {
      previousPositions[i] = {};
    }
    if (!lerpedBasePositions[i]) {
      lerpedBasePositions[i] = {};
    }
    if (!lerpedPipPositions[i]) {
      lerpedPipPositions[i] = {};
    }
    
    // Draw each finger
    for (let finger in FINGER_TIPS) {
      let tipIndex = FINGER_TIPS[finger];
      let baseIndex = FINGER_BASES[finger];
      let pipIndex = FINGER_PIPS[finger];
      let tip = landmarks[tipIndex];
      let base = landmarks[baseIndex];
      let pip = landmarks[pipIndex];
      
      // Scale from video coordinates (640x480) to canvas coordinates
      // Note: We don't mirror here because the dots buffer will be mirrored when displayed
      let targetTipX = tip[0] * scaleX + normalizeOffsetX;
      let targetTipY = tip[1] * scaleY + normalizeOffsetY;
      let targetBaseX = base[0] * scaleX + normalizeOffsetX;
      let targetBaseY = base[1] * scaleY + normalizeOffsetY;
      let targetPipX = pip[0] * scaleX + normalizeOffsetX;
      let targetPipY = pip[1] * scaleY + normalizeOffsetY;
      
      // Get or initialize lerped position and Kalman filters for this finger
      let key = finger;
      if (!lerpedPositions[i][key]) {
        lerpedPositions[i][key] = { x: targetTipX, y: targetTipY };
        previousPositions[i][key] = { x: targetTipX, y: targetTipY };
      }
      if (!lerpedBasePositions[i][key]) {
        lerpedBasePositions[i][key] = { x: targetBaseX, y: targetBaseY };
      }
      if (!lerpedPipPositions[i][key]) {
        lerpedPipPositions[i][key] = { x: targetPipX, y: targetPipY };
      }

      // Initialize Kalman filters lazily for this hand/finger
      if (!kalmanFilters[i]) {
        kalmanFilters[i] = {};
      }
      if (!kalmanFilters[i][key]) {
        kalmanFilters[i][key] = {
          tip: new KalmanFilter2D(),
          base: new KalmanFilter2D(),
          pip: new KalmanFilter2D()
        };
      }

      // Map easing slider to Kalman process noise (higher slider = more responsive = higher process noise)
      let sliderVal = easingSlider ? parseFloat(easingSlider.value()) : 25;
      // Map slider range [3..100] to process noise [0.5..50] (exponential for better feel)
      let processNoise = 0.5 * Math.pow(100, sliderVal / 100);
      let kfTip = kalmanFilters[i][key].tip;
      let kfBase = kalmanFilters[i][key].base;
      let kfPip = kalmanFilters[i][key].pip;
      kfTip.q = processNoise;
      kfBase.q = processNoise;
      kfPip.q = processNoise;

      // Compute dt in seconds
      let now = performance.now();
      let dt = lastFrameTime > 0 ? (now - lastFrameTime) / 1000 : 1 / 60;
      dt = Math.min(dt, 0.1); // Cap at 100ms to avoid huge jumps

      // Kalman predict + update for each position (tip, base, pip)
      kfTip.predict(dt);
      kfTip.update(targetTipX, targetTipY);
      kfBase.predict(dt);
      kfBase.update(targetBaseX, targetBaseY);
      kfPip.predict(dt);
      kfPip.update(targetPipX, targetPipY);

      // Write Kalman-filtered output into lerpedPositions (keeps all downstream code unchanged)
      lerpedPositions[i][key].x = kfTip.x;
      lerpedPositions[i][key].y = kfTip.y;
      lerpedBasePositions[i][key].x = kfBase.x;
      lerpedBasePositions[i][key].y = kfBase.y;
      lerpedPipPositions[i][key].x = kfPip.x;
      lerpedPipPositions[i][key].y = kfPip.y;
      
      // Get stroke weight from slider
      let strokeWeight = strokeWeightSlider ? parseFloat(strokeWeightSlider.value()) : 50;
      
      // Get the assigned color for this finger
      let fingerColor = fingerColors[i][finger];
      let c = color(fingerColor);
      
      // Draw rectangle from base to tip (or circle if finger is too short, or bezier if bent)
      // The centers of each short side should lie on the base and tip
      let baseX = lerpedBasePositions[i][key].x;
      let baseY = lerpedBasePositions[i][key].y;
      let tipX = lerpedPositions[i][key].x;
      let tipY = lerpedPositions[i][key].y;
      let pipX = lerpedPipPositions[i][key].x;
      let pipY = lerpedPipPositions[i][key].y;
      
      // Calculate rectangle dimensions
      // Width is based on raw hand scale (larger when hand is closer)
      let rawScale = getRawHandScale(i); // Use this hand's raw scale
      // Scale raw scale to reasonable multiplier (raw scale is typically 50-200 pixels)
      let scaleMultiplier = rawScale / 100;
      // Scale stroke weight proportionally with canvas size (scaleX = scaleY for 4:3 aspect ratio)
      let rectWidth = strokeWeight * scaleMultiplier * scaleX;
      let rectHeight = dist(baseX, baseY, tipX, tipY);
      
      // Calculate finger's relative length (finger length / raw scale)
      let fingerRelativeLength = 1.0; // Default value
      if (rawScale > 0) {
        // Get actual finger length from landmarks (in video space, then scale to canvas)
        let tipIndex = FINGER_TIPS[finger];
        let baseIndex = FINGER_BASES[finger];
        let tipLandmark = landmarks[tipIndex];
        let baseLandmark = landmarks[baseIndex];
        let fingerLengthPixels = dist2D(tipLandmark, baseLandmark);
        fingerRelativeLength = fingerLengthPixels / rawScale;
      }
      
      // Calculate angle at PIP joint between base, PIP, and tip
      // Returns 0-180 degrees: 180 = straight, <180 = bent
      let angle = calculateAngle(
        [baseX, baseY],
        [pipX, pipY],
        [tipX, tipY]
      );
      
      // Calculate deviation from straight (180 degrees)
      // If deviation > 30 degrees, finger is bent enough for bezier
      let deviationFromStraight = 180 - angle;
      
      // Check if distances from base/tip to PIP are sufficient for bezier
      // Calculate distances in video space (from original landmarks) for accurate comparison
      let pipLandmark = landmarks[pipIndex];
      let baseLandmark = landmarks[baseIndex];
      let tipLandmark = landmarks[tipIndex];
      
      let baseToPipDistance = dist2D(baseLandmark, pipLandmark);
      let tipToPipDistance = dist2D(tipLandmark, pipLandmark);
      let minDistanceThreshold = rawScale * 0.2; // 20% of raw scale
      
      let distancesSufficient = baseToPipDistance >= minDistanceThreshold && 
                                tipToPipDistance >= minDistanceThreshold;
      
      // Set finger length to always be 2x its width, with tip always at fingertip
      // Calculate direction vector from base to tip
      let dx = tipX - baseX;
      let dy = tipY - baseY;
      let baseToTipLength = Math.sqrt(dx * dx + dy * dy);
      
      // Create drawing positions where length is exactly 2x width
      let drawTipX = tipX; // Tip always stays at fingertip
      let drawTipY = tipY;
      
      let drawBaseX, drawBaseY;
      if (baseToTipLength > 0.001) {
        // Normalize direction vector
        let dirX = dx / baseToTipLength;
        let dirY = dy / baseToTipLength;
        
        // Set base position so distance from base to tip equals 2 * rectWidth
        // Base is in the opposite direction from tip
        let targetLength = 2 * rectWidth;
        drawBaseX = tipX - dirX * targetLength;
        drawBaseY = tipY - dirY * targetLength;
      } else {
        // Fallback if length is too small
        drawBaseX = baseX;
        drawBaseY = baseY;
      }
      
      // Adjust PIP proportionally along the new base-to-tip line
      let drawPipX, drawPipY;
      if (baseToTipLength > 0.001) {
        // Calculate PIP's relative position along the original base-to-tip line
        let pipDx = pipX - baseX;
        let pipDy = pipY - baseY;
        // Project PIP onto the base-to-tip line to find its relative position
        let pipProjection = (pipDx * dx + pipDy * dy) / (baseToTipLength * baseToTipLength);
        // Clamp to [0, 1] to ensure PIP is between base and tip
        pipProjection = Math.max(0, Math.min(1, pipProjection));
        
        // Calculate new PIP position along the adjusted base-to-tip line
        let newDx = drawTipX - drawBaseX;
        let newDy = drawTipY - drawBaseY;
        drawPipX = drawBaseX + newDx * pipProjection;
        drawPipY = drawBaseY + newDy * pipProjection;
      } else {
        drawPipX = pipX;
        drawPipY = pipY;
      }
      
      // Initialize Paper.js shape storage for this hand/finger if needed
      if (!paperShapes[i]) {
        paperShapes[i] = {};
      }
      if (!paperShapes[i][key]) {
        paperShapes[i][key] = { shape: null, type: null, color: fingerColor, rectWidth: null, rectHeight: null, strokeWidth: null };
      }
      
      // Determine shape type and create/update Paper.js shapes
      let fingerMultiplier = FINGER_LENGTH_MULTIPLIERS[finger] || 1.0;
      
      // Hysteresis thresholds for circle/rectangle transition
      // When in circle state, use higher threshold to transition out (prevents flickering)
      // When in rectangle/bezier state, use lower threshold to transition to circle
      const currentState = paperShapes[i][key].type;
      const baseThreshold = 0.55 * fingerMultiplier;
      const hysteresisRange = 0.1 * fingerMultiplier; // 10% hysteresis range
      let circleThreshold;
      if (currentState === 'circle') {
        // Currently circle: use higher threshold to transition to rectangle/bezier
        circleThreshold = baseThreshold + hysteresisRange;
      } else {
        // Currently rectangle or bezier: use lower threshold to transition to circle
        circleThreshold = baseThreshold - hysteresisRange;
      }
      
      // Hysteresis thresholds for bezier/rectangle transition
      // When in bezier state, use lower threshold to transition to rectangle
      // When in rectangle state, use higher threshold to transition to bezier
      let bezierDeviationThreshold;
      if (currentState === 'bezier') {
        // Currently bezier: use lower threshold to transition to rectangle
        bezierDeviationThreshold = 25;
      } else {
        // Currently rectangle or circle: use higher threshold to transition to bezier
        bezierDeviationThreshold = 35;
      }
      
      let currentShapeType = null;
      let paperShape = null;
      
      if (fingerRelativeLength < circleThreshold) {
        // Circle shape
        currentShapeType = 'circle';
        let circleDiameter = rectWidth * 1.28;
        let circleRadius = circleDiameter / 2;
        
        if (paperShapes[i][key].type !== 'circle' || !paperShapes[i][key].shape) {
          // Create new circle
          if (paperShapes[i][key].shape) {
            paperShapes[i][key].shape.remove();
          }
          paperShape = new paper.Shape.Circle(new paper.Point(drawTipX, drawTipY), circleRadius);
          paperShapes[i][key].shape = paperShape;
          paperShapes[i][key].type = 'circle';
        } else {
          // Update existing circle - recreate if size changed significantly
          paperShape = paperShapes[i][key].shape;
          const currentRadius = paperShape.bounds.width / 2;
          if (Math.abs(currentRadius - circleRadius) > 0.1) {
            // Size changed, recreate
            paperShape.remove();
            paperShape = new paper.Shape.Circle(new paper.Point(drawTipX, drawTipY), circleRadius);
            paperShapes[i][key].shape = paperShape;
          } else {
            // Just update position
            paperShape.position = new paper.Point(drawTipX, drawTipY);
          }
        }
      } else if (deviationFromStraight > bezierDeviationThreshold && distancesSufficient) {
        // Bezier curve shape
        currentShapeType = 'bezier';

        let baseToPipX = pipX - drawBaseX;
        let baseToPipY = pipY - drawBaseY;
        let tipToPipX = pipX - drawTipX;
        let tipToPipY = pipY - drawTipY;
        
        // Control point 1: extends from base toward PIP, halfway, then moved 20% closer to tip
        let cp1X = drawBaseX + baseToPipX / 2;
        let cp1Y = drawBaseY + baseToPipY / 2;
        // Move 20% closer to tip
        cp1X = cp1X * 0.8 + drawTipX * 0.2;
        cp1Y = cp1Y * 0.8 + drawTipY * 0.2;
        
        // Control point 2: extends from tip toward PIP, halfway
        let cp2X = drawTipX + tipToPipX * .3;
        let cp2Y = drawTipY + tipToPipY * .3;
        
        if (paperShapes[i][key].type !== 'bezier' || !paperShapes[i][key].shape) {
          // Create new bezier path
          if (paperShapes[i][key].shape) {
            paperShapes[i][key].shape.remove();
          }
          paperShape = new paper.Path();
          paperShape.add(new paper.Segment(new paper.Point(drawBaseX, drawBaseY), null, new paper.Point(cp1X - drawBaseX, cp1Y - drawBaseY)));
          paperShape.add(new paper.Segment(new paper.Point(drawTipX, drawTipY), new paper.Point(cp2X - drawTipX, cp2Y - drawTipY), null));
          paperShapes[i][key].shape = paperShape;
          paperShapes[i][key].type = 'bezier';
          paperShapes[i][key].strokeWidth = rectWidth; // Store stroke width for outline conversion
      } else {
          // Update existing bezier path
          paperShape = paperShapes[i][key].shape;
          const segments = paperShape.segments;
          if (segments.length >= 2) {
            // Update first segment (base)
            segments[0].point = new paper.Point(drawBaseX, drawBaseY);
            segments[0].handleOut = new paper.Point(cp1X - drawBaseX, cp1Y - drawBaseY);
            // Update second segment (tip)
            segments[1].point = new paper.Point(drawTipX, drawTipY);
            segments[1].handleIn = new paper.Point(cp2X - drawTipX, cp2Y - drawTipY);
          }
          // Update stroke width
          paperShapes[i][key].strokeWidth = rectWidth;
        }
      } else {
        // Rectangle shape
        currentShapeType = 'rect';
        let rectAngle = atan2(drawTipY - drawBaseY, drawTipX - drawBaseX);
        let midX = (drawBaseX + drawTipX) / 2;
        let midY = (drawBaseY + drawTipY) / 2;
        let drawRectHeight = 1.8 * rectWidth;
        
        if (paperShapes[i][key].type !== 'rect' || !paperShapes[i][key].shape) {
          // Create new rectangle
          if (paperShapes[i][key].shape) {
            paperShapes[i][key].shape.remove();
          }
          // Create rectangle centered at origin, then rotate and translate
          const rectBounds = new paper.Rectangle(
            new paper.Point(-drawRectHeight / 2, -rectWidth / 2),
            new paper.Size(drawRectHeight, rectWidth)
          );
          paperShape = new paper.Shape.Rectangle(rectBounds);
          paperShape.rotate(rectAngle * (180 / Math.PI)); // Convert radians to degrees, rotate around center (origin)
          paperShape.position = new paper.Point(midX, midY); // Translate to final position
          paperShapes[i][key].shape = paperShape;
          paperShapes[i][key].type = 'rect';
          paperShapes[i][key].rectWidth = rectWidth; // Store original dimensions
          paperShapes[i][key].rectHeight = drawRectHeight; // Store original dimensions
        } else {
          // Update existing rectangle - update position and rotation instead of recreating
          paperShape = paperShapes[i][key].shape;
          
          // Check if dimensions changed significantly
          const currentWidth = paperShapes[i][key].rectWidth;
          const currentHeight = paperShapes[i][key].rectHeight;
          const sizeChanged = Math.abs(currentWidth - rectWidth) > 0.1 || 
                              Math.abs(currentHeight - drawRectHeight) > 0.1;
          
          if (sizeChanged) {
            // Only recreate if size changed significantly
            paperShape.remove();
            // Create rectangle centered at origin, then rotate and translate
            const rectBounds = new paper.Rectangle(
              new paper.Point(-drawRectHeight / 2, -rectWidth / 2),
              new paper.Size(drawRectHeight, rectWidth)
            );
            paperShape = new paper.Shape.Rectangle(rectBounds);
            paperShape.rotate(rectAngle * (180 / Math.PI)); // Convert radians to degrees, rotate around center (origin)
            paperShape.position = new paper.Point(midX, midY); // Translate to final position
            paperShapes[i][key].shape = paperShape;
            paperShapes[i][key].rectWidth = rectWidth; // Store original dimensions
            paperShapes[i][key].rectHeight = drawRectHeight; // Store original dimensions
          } else {
            // Just update position and rotation (much faster!)
            paperShape.position = new paper.Point(midX, midY);
            paperShape.rotation = rectAngle * (180 / Math.PI);
          }
        }
      }
      
      // Update stored color
      paperShapes[i][key].color = fingerColor;
      
      // Export Paper.js shape to p5 drawing commands
      if (paperShape) {
        if (currentShapeType === 'circle') {
          exportPaperCircleToP5(paperShape, c, handsBuffer);
        } else if (currentShapeType === 'bezier') {
          exportPaperBezierToP5(paperShape, c, rectWidth, handsBuffer);
        } else if (currentShapeType === 'rect') {
          exportPaperRectangleToP5(paperShape, c, handsBuffer, paperShapes[i][key].rectWidth, paperShapes[i][key].rectHeight);
        }
      }
    }

    
    // Compute intersections for all pairs of finger shapes for this hand (only if enabled)
    if (showIntersections) {
      const fingerNames = Object.keys(FINGER_TIPS);
      const fingerShapes = [];
      
      // Collect all valid finger shapes for this hand
      for (let fingerName of fingerNames) {
        if (paperShapes[i] && paperShapes[i][fingerName] && paperShapes[i][fingerName].shape) {
          fingerShapes.push({
            name: fingerName,
            shape: paperShapes[i][fingerName].shape,
            shapeData: paperShapes[i][fingerName] // Store full shape data for access to stroke width, etc.
          });
        }
      }
      
      // Compute intersection for each pair of finger shapes
      for (let j = 0; j < fingerShapes.length; j++) {
        for (let k = j + 1; k < fingerShapes.length; k++) {
          const shape1 = fingerShapes[j].shape;
          const shape2 = fingerShapes[k].shape;
          const shapeData1 = fingerShapes[j].shapeData;
          const shapeData2 = fingerShapes[k].shapeData;
          
          // Get colors of the two shapes
          const color1 = shapeData1 ? shapeData1.color : null;
          const color2 = shapeData2 ? shapeData2.color : null;
          
          try {
            // Convert shapes to paths if needed (pass stroke width for bezier paths)
            const path1 = shapeToPath(shape1, shapeData1 ? shapeData1.strokeWidth : null);
            const path2 = shapeToPath(shape2, shapeData2 ? shapeData2.strokeWidth : null);
            
            if (path1 && path2) {
              // Clone paths for intersection (boolean operations modify the original)
              const path1Clone = path1.clone();
              const path2Clone = path2.clone();
              
              // Compute intersection
              const intersection = path1Clone.intersect(path2Clone);
              
              if (intersection && intersection.segments && intersection.segments.length > 0) {
                // Determine intersection color from the two source colors
                let intersectionColor = '#000000'; // Default to black
                if (color1 && color2 && typeof color1 === 'string' && typeof color2 === 'string') {
                  intersectionColor = getIntersectionColor(color1, color2);
                }
                
                // Ensure we have a valid color (fallback to black)
                if (!intersectionColor || typeof intersectionColor !== 'string') {
                  intersectionColor = '#000000';
                }
                
                // Export intersection to p5 with mapped color
                exportPaperPathToP5(intersection, handsBuffer, intersectionColor);
                
                // Clean up cloned paths
                path1Clone.remove();
                path2Clone.remove();
                if (intersection !== path1Clone && intersection !== path2Clone) {
                  intersection.remove();
                }
              } else {
                // Clean up if no intersection
                path1Clone.remove();
                path2Clone.remove();
              }
            }
          } catch (error) {
            // Silently handle intersection errors (e.g., no intersection, invalid geometry)
            console.debug('Intersection error:', error);
          }
        }
      }
    }
  }
  
  // Clean up positions, colors, and Paper.js shapes for hands that are no longer detected
  for (let handIndex in lerpedPositions) {
    if (parseInt(handIndex) >= bufferedHands.length) {
      delete lerpedPositions[handIndex];
      delete previousPositions[handIndex];
      delete lerpedBasePositions[handIndex];
      delete lerpedPipPositions[handIndex];
      delete fingerColors[handIndex];

      // Clean up Kalman filters and orientation filters for this hand
      delete kalmanFilters[handIndex];
      if (orientationFilters[handIndex]) {
        orientationFilters[handIndex].reset();
        delete orientationFilters[handIndex];
      }
      delete fingerSpread[handIndex];

      // Clean up Paper.js shapes for this hand
      if (paperShapes[handIndex]) {
        for (let fingerName in paperShapes[handIndex]) {
          if (paperShapes[handIndex][fingerName].shape) {
            paperShapes[handIndex][fingerName].shape.remove();
          }
        }
        delete paperShapes[handIndex];
      }
    }
  }
}

function drawDebugInfo() {
  // Scale factors to convert from video space (640x480) to canvas space
  const scaleX = width / 640;
  const scaleY = height / 480;
  
  // Get buffered hands for debug display
  let bufferedHands = getBufferedHands();
  
  // Calculate normalization offset if enabled
  const normalizeResult = calculateNormalizeOffset(bufferedHands, scaleX, scaleY);
  const normalizeOffsetX = normalizeResult.offsetX;
  const normalizeOffsetY = normalizeResult.offsetY;
  bufferedHands = normalizeResult.hands;
  
  // Highlight base, tip, and PIP indices
  let highlightedIndices = new Set();
  for (let finger in FINGER_TIPS) {
    highlightedIndices.add(FINGER_TIPS[finger]);
    highlightedIndices.add(FINGER_BASES[finger]);
    highlightedIndices.add(FINGER_PIPS[finger]);
  }
  
  // Store landmark positions for text drawing (outside mirrored space)
  let landmarkPositions = [];
  
  // Draw on main canvas, mirrored to match video
  push();
  translate(width, 0);
  scale(-1, 1);
  
  for (let i = 0; i < bufferedHands.length; i++) {
    let hand = bufferedHands[i];
    let landmarks = hand.landmarks;
    
    // Draw all landmarks (circles only, text will be drawn outside mirrored space)
    for (let j = 0; j < landmarks.length; j++) {
      let landmark = landmarks[j];
      let x = landmark[0] * scaleX + normalizeOffsetX;
      let y = landmark[1] * scaleY + normalizeOffsetY;
      
      // Store position for text drawing (with mirrored x coordinate)
      landmarkPositions.push({
        index: j,
        x: width - x, // Mirror x coordinate
        y: y,
        isHighlighted: highlightedIndices.has(j)
      });
      
      // Check if this index should be highlighted
      let isHighlighted = highlightedIndices.has(j);
      
      if (isHighlighted) {
        // Draw highlighted landmark with larger circle and bright color
        fill(255, 255, 0, 200); // Yellow highlight
        stroke(0, 0, 0, 255);
        strokeWeight(2);
        circle(x, y, 12);
      } else {
        // Draw regular landmark with smaller circle
        fill(200, 200, 200, 150);
        stroke(100, 100, 100, 200);
        strokeWeight(1);
        circle(x, y, 6);
      }
    }
    
  }
  
  pop();
  
  // Draw text/numbers outside mirrored space so they're readable
  for (let pos of landmarkPositions) {
    if (pos.isHighlighted) {
      fill(0, 0, 0, 255);
      noStroke();
      textAlign(CENTER, CENTER);
      textSize(10);
      text(pos.index, pos.x, pos.y);
    } else {
      fill(100, 100, 100, 200);
      noStroke();
      textAlign(CENTER, CENTER);
      textSize(8);
      text(pos.index, pos.x, pos.y);
    }
  }
  
  // Draw finger length relative to raw scale (only for first hand, outside mirrored space)
  if (bufferedHands.length > 0) {
    const landmarks = bufferedHands[0].landmarks;
    const rawScale = getRawHandScale(0); // Use first hand's raw scale
    
    if (rawScale > 0 && landmarks.length >= 21) {
      for (let finger in FINGER_TIPS) {
        const tipIndex = FINGER_TIPS[finger];
        const baseIndex = FINGER_BASES[finger];
        
        const tip = landmarks[tipIndex];
        const base = landmarks[baseIndex];
        
        // Calculate finger length in pixel space
        const fingerLength = dist2D(tip, base);
        
        // Calculate relative length (finger length / raw scale)
        const relativeLength = fingerLength / rawScale;
        
        // Calculate tip position in canvas space with mirrored x
        const tipX = width - (tip[0] * scaleX + normalizeOffsetX);
        const tipY = tip[1] * scaleY + normalizeOffsetY;
        
        // Draw relative length text at finger tip
        push();
        fill(0, 0, 0, 255);
        noStroke();
        textAlign(CENTER, BOTTOM);
        textSize(10);
        // Offset text slightly above the tip
        text(relativeLength.toFixed(2), tipX, tipY - 8);
        pop();
      }
    }
  }
  
  // Draw bezier control points for fingers rendered as bezier curves
  // Draw on main canvas, mirrored to match video
  push();
  translate(width, 0);
  scale(-1, 1);
  
  for (let i = 0; i < bufferedHands.length; i++) {
    if (!lerpedPositions[i] || !lerpedBasePositions[i] || !lerpedPipPositions[i]) {
      continue;
    }
    
    const landmarks = bufferedHands[i].landmarks;
    const rawScale = getRawHandScale(i); // Use this hand's raw scale
    
    for (let finger in FINGER_TIPS) {
      const key = finger;
      if (!lerpedPositions[i][key] || !lerpedBasePositions[i][key] || !lerpedPipPositions[i][key]) {
        continue;
      }
      
      // Get lerped positions (these are in canvas space, not mirrored)
      const baseX = lerpedBasePositions[i][key].x;
      const baseY = lerpedBasePositions[i][key].y;
      const tipX = lerpedPositions[i][key].x;
      const tipY = lerpedPositions[i][key].y;
      const pipX = lerpedPipPositions[i][key].x;
      const pipY = lerpedPipPositions[i][key].y;
      
      // Calculate angle to determine if bezier is being used
      // Returns 0-180 degrees: 180 = straight, <180 = bent
      const angle = calculateAngle(
        [baseX, baseY],
        [pipX, pipY],
        [tipX, tipY]
      );
      
      // Calculate deviation from straight (180 degrees)
      const deviationFromStraight = 180 - angle;
      
      // Check if distances from base/tip to PIP are sufficient for bezier
      const pipIndex = FINGER_PIPS[finger];
      const baseIndex = FINGER_BASES[finger];
      const tipIndex = FINGER_TIPS[finger];
      const pipLandmark = landmarks[pipIndex];
      const baseLandmark = landmarks[baseIndex];
      const tipLandmark = landmarks[tipIndex];
      
      const baseToPipDistance = dist2D(baseLandmark, pipLandmark);
      const tipToPipDistance = dist2D(tipLandmark, pipLandmark);
      const minDistanceThreshold = rawScale * 0.2; // 20% of raw scale
      
      const distancesSufficient = baseToPipDistance >= minDistanceThreshold && 
                                  tipToPipDistance >= minDistanceThreshold;
      
      // Use same hysteresis logic as in drawHands for consistency
      const currentState = paperShapes[i] && paperShapes[i][key] ? paperShapes[i][key].type : null;
      let bezierDeviationThreshold;
      if (currentState === 'bezier') {
        // Currently bezier: use lower threshold to transition to rectangle
        bezierDeviationThreshold = 25;
      } else {
        // Currently rectangle or circle: use higher threshold to transition to bezier
        bezierDeviationThreshold = 35;
      }
      
      // Only draw control points if deviation exceeds threshold and distances are sufficient (bezier is being used)
      if (deviationFromStraight > bezierDeviationThreshold && distancesSufficient) {
        // Calculate the same adjusted positions used in actual drawing
        // Get stroke weight from slider (same as in drawHands)
        const strokeWeightValue = strokeWeightSlider ? parseFloat(strokeWeightSlider.value()) : 50;
        
        // Calculate rectWidth (same as in drawHands)
        const scaleMultiplier = rawScale / 100;
        // Scale stroke weight proportionally with canvas size (scaleX = scaleY for 4:3 aspect ratio)
        const rectWidth = strokeWeightValue * scaleMultiplier * scaleX;
        
        // Calculate adjusted drawing positions (same logic as in drawHands)
        // Set finger length to always be 2x its width, with tip always at fingertip
        let dx = tipX - baseX;
        let dy = tipY - baseY;
        let baseToTipLength = Math.sqrt(dx * dx + dy * dy);
        
        // Create drawing positions where length is exactly 2x width
        let drawTipX = tipX; // Tip always stays at fingertip
        let drawTipY = tipY;
        
        let drawBaseX, drawBaseY;
        if (baseToTipLength > 0.001) {
          // Normalize direction vector
          let dirX = dx / baseToTipLength;
          let dirY = dy / baseToTipLength;
          
          // Set base position so distance from base to tip equals 2 * rectWidth
          // Base is in the opposite direction from tip
          let targetLength = 2 * rectWidth;
          drawBaseX = tipX - dirX * targetLength;
          drawBaseY = tipY - dirY * targetLength;
        } else {
          // Fallback if length is too small
          drawBaseX = baseX;
          drawBaseY = baseY;
        }
        
        // Calculate control points using the same logic as in drawHands
        // Note: uses original pipX/pipY (not adjusted), same as actual drawing
        const baseToPipX = pipX - drawBaseX;
        const baseToPipY = pipY - drawBaseY;
        const tipToPipX = pipX - drawTipX;
        const tipToPipY = pipY - drawTipY;
        
        // Control point 1: extends from base toward PIP, halfway, then moved 20% closer to tip
        let cp1X = drawBaseX + baseToPipX / 2;
        let cp1Y = drawBaseY + baseToPipY / 2;
        // Move 20% closer to tip
        cp1X = cp1X * 0.8 + drawTipX * 0.2;
        cp1Y = cp1Y * 0.8 + drawTipY * 0.2;
        
        // Control point 2: extends from tip toward PIP, halfway
        const cp2X = drawTipX + tipToPipX * .3;
        const cp2Y = drawTipY + tipToPipY * .3;
        
        // Draw control point 1 (from base)
        fill(255, 0, 0, 100); // Red
        noStroke();
        // strokeWeight(1);
        circle(cp1X, cp1Y, 8);
        
        // Draw control point 2 (from tip)
        circle(cp2X, cp2Y, 8);
        
        // Draw control arms (lines from adjusted base/tip to control points)
        stroke(150, 150, 150, 150);
        strokeWeight(1);
        // Dashed line style
        drawingContext.setLineDash([5, 5]);
        line(drawBaseX, drawBaseY, cp1X, cp1Y);
        line(drawTipX, drawTipY, cp2X, cp2Y);
        drawingContext.setLineDash([]); // Reset to solid
      }
    }
  }
  
  pop();
  
  // Draw hand orientation angle visualization (only for first hand, outside mirrored space)
  if (bufferedHands.length > 0 && bufferedHands[0].landmarks.length >= 10) {
    const landmarks = bufferedHands[0].landmarks;
    const wrist = landmarks[0]; // Node 0: wrist
    const middleMCP = landmarks[9]; // Node 9: middle MCP
    
    // Calculate positions in canvas space and mirror x coordinates manually
    const wristX = width - (wrist[0] * scaleX + normalizeOffsetX); // Mirror x coordinate
    const wristY = wrist[1] * scaleY + normalizeOffsetY;
    const mcpX = width - (middleMCP[0] * scaleX + normalizeOffsetX); // Mirror x coordinate
    const mcpY = middleMCP[1] * scaleY + normalizeOffsetY;
    
    // Calculate angle in radians (normal coordinate space, not mirrored)
    const dx = mcpX - wristX;
    const dy = mcpY - wristY;
    const angle = atan2(dy, dx);
    
    // Length of lines for visualization
    const lineLength = 80;
    
    // Draw filled angle region
    push();
    translate(wristX, wristY);
    
    // Draw filled arc/sector
    fill(173, 216, 230, 150); // Light blue, semi-transparent
    noStroke();
    beginShape();
    vertex(0, 0); // Origin at wrist
    
    // Draw arc from 0 to angle
    const steps = Math.max(10, Math.abs(angle) * 20); // Number of steps based on angle
    const stepSize = angle / steps;
    for (let s = 0; s <= steps; s++) {
      const a = stepSize * s;
      const x = cos(a) * lineLength;
      const y = sin(a) * lineLength;
      vertex(x, y);
    }
    endShape(CLOSE);
    
    // Draw reference line (horizontal to the right)
    stroke(0, 0, 0, 200);
    strokeWeight(2);
    line(0, 0, lineLength, 0);
    
    // Draw line from wrist to middle MCP
    stroke(0, 0, 0, 200);
    strokeWeight(2);
    line(0, 0, dx, dy);
    
    pop();
    
    // Draw angle text next to the angle
    push();
    fill(0, 0, 0, 255);
    noStroke();
    textAlign(LEFT, CENTER);
    textSize(12);
    // Position text along the angle line, offset slightly
    const textOffsetX = cos(angle) * (lineLength + 20);
    const textOffsetY = sin(angle) * (lineLength + 20);
    text(handOrientation.toFixed(1) + "°", wristX + textOffsetX, wristY + textOffsetY);
    pop();
  }

  // Draw signal processing debug info (finger spread, KF velocity, orientation comparison)
  push();
  fill(0, 0, 0, 220);
  noStroke();
  textAlign(LEFT, TOP);
  textSize(11);
  let debugY = 10;
  const debugX = 10;
  const lineH = 14;

  text("── Signal Processing ──", debugX, debugY);
  debugY += lineH + 2;

  for (let hi = 0; hi < bufferedHands.length; hi++) {
    text("Hand " + hi + ":", debugX, debugY);
    debugY += lineH;

    // Finger spread
    const spread = fingerSpread[hi];
    if (spread !== undefined) {
      text("  fingerSpread: " + spread.toFixed(3), debugX, debugY);
      debugY += lineH;
    }

    // KF velocity from index finger tip (representative)
    if (kalmanFilters[hi] && kalmanFilters[hi]["index"] && kalmanFilters[hi]["index"].tip.isReady) {
      const kf = kalmanFilters[hi]["index"].tip;
      text("  KF vel (index): vx=" + kf.vx.toFixed(1) + " vy=" + kf.vy.toFixed(1) + " spd=" + kf.speed.toFixed(1), debugX, debugY);
      debugY += lineH;
    }

    // Filtered vs raw orientation (only for hand 0)
    if (hi === 0) {
      text("  orientation: filtered=" + handOrientation.toFixed(1) + "° raw=" + rawHandOrientation.toFixed(1) + "°", debugX, debugY);
      debugY += lineH;
    }

    debugY += 4; // gap between hands
  }
  pop();
}
