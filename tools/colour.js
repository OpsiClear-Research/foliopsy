// Read any CSS colour by painting it. Returns sRGB channels from 0 to 255 with their opacity, or null for anything that
// isn't a colour. A wide-gamut colour is clipped as the browser would clip it. `paint` gives a flat colour's channels
// after a CSS filter.
function colourReader() {
    // The canvas is never added to the page. A form called "createElement" would replace the document's own.
    const element = Document.prototype.createElement.call(document, 'canvas'), known = new Map();
    element.width = element.height = 1;
    const canvas = element.getContext('2d', {willReadFrequently: true});
    const NUM = '[+-]?(?:\\d+(?:\\.\\d*)?|\\.\\d+)(?:e[+-]?\\d+)?';
    const COLOR4_RE = new RegExp(`^([a-z-]+\\([^()]*?)(?:\\s*\\/\\s*(${NUM}%?|none))?\\)$`, 'i');
    const SRGB_RE = new RegExp(`^color\\(srgb\\s+(${NUM}|none)\\s+(${NUM}|none)\\s+(${NUM}|none)$`, 'i');
    function parseAlpha(token) {
        if (token === undefined) return 1;
        if (token.toLowerCase() === 'none') return 0;
        const raw = token.endsWith('%') ? parseFloat(token) / 100 : parseFloat(token);
        return Number.isFinite(raw) ? Math.min(1, Math.max(0, raw)) : null;
    }
    function paint(css, filter = 'none') {
        canvas.clearRect(0, 0, 1, 1);
        canvas.filter = filter;
        canvas.fillStyle = css;
        canvas.fillRect(0, 0, 1, 1);
        return Array.from(canvas.getImageData(0, 0, 1, 1).data).slice(0, 3);
    }
    function colour(css) {
        if (known.has(css)) return known.get(css);
        const flat = /^rgba?\((\d+), (\d+), (\d+)(?:, ([\d.]+))?\)$/.exec(css);
        let value = null;
        // Chrome keeps the opacity of rgba() in 255ths but prints it rounded: 45.6% is really 116/255.
        if (flat) value = [+flat[1], +flat[2], +flat[3], flat[4] === undefined ? 1 : Math.round(flat[4] * 255) / 255];
        else if (css.length < 200) {
            const [, solid, alphaTok] = COLOR4_RE.exec(css.trim()) || [];
            const alpha = solid && parseAlpha(alphaTok);
            if (solid && alpha !== null && !solid.includes('/')) {
                const srgb = SRGB_RE.exec(solid);
                const rgb = srgb
                    ? srgb.slice(1).map(v => v.toLowerCase() === 'none' ? 0 : Math.min(255, Math.max(0, 255 * +v)))
                    : CSS.supports('color', `${solid})`) && paint(`${solid})`);
                if (rgb) value = [...rgb, alpha];
            }
        }
        known.set(css, value);
        return value;
    }
    // Not every browser lets a canvas try a filter.
    return {colour, paint, filters: 'filter' in canvas};
}
