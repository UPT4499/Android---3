package org.simplecam;

import android.app.Activity;
import android.graphics.Matrix;
import android.view.TextureView;
import android.view.View;
import android.widget.FrameLayout;

/**
 * Owns one native TextureView (the video picture of one camera tile) and moves it.
 * All work runs on the Android UI thread in plain Java, so it never waits for Python
 * (the Python interpreter lock was delaying the old pyjnius-based moves by seconds).
 */
public class VideoPlacer {
    private final Activity act;
    private volatile TextureView view;
    private int x = 0, y = 0, w = 2, h = 2;
    private boolean visible = true;
    private boolean pending = false;
    private int lpW = -1, lpH = -1;
    private float zoom = 1f, panX = 0f, panY = 0f;
    private boolean zoomPending = false;

    public VideoPlacer(Activity activity) {
        this.act = activity;
    }

    /** Create the TextureView (asynchronously, on the UI thread). Safe to call more than once. */
    public void create() {
        act.runOnUiThread(new Runnable() {
            @Override
            public void run() {
                if (view != null) return;
                TextureView v = new TextureView(act);
                v.setClickable(false);
                v.setFocusable(false);
                FrameLayout.LayoutParams lp = new FrameLayout.LayoutParams(2, 2);
                lp.gravity = 51; // TOP | LEFT
                act.addContentView(v, lp);
                lpW = 2;
                lpH = 2;
                view = v;
            }
        });
    }

    /** The TextureView, or null until create() has run. */
    public TextureView getView() {
        return view;
    }

    /** Ask for a new position/size (screen pixels, origin top-left). Only the latest request is applied. */
    public synchronized void place(int nx, int ny, int nw, int nh, boolean vis) {
        x = nx;
        y = ny;
        w = nw;
        h = nh;
        visible = vis;
        if (!pending) {
            pending = true;
            act.runOnUiThread(applier);
        }
    }

    /** Digital zoom: z = 1..6, pan as a fraction of the view size. */
    public synchronized void setZoom(float z, float px, float py) {
        zoom = z;
        panX = px;
        panY = py;
        if (!zoomPending) {
            zoomPending = true;
            act.runOnUiThread(zoomApplier);
        }
    }

    private final Runnable zoomApplier = new Runnable() {
        @Override
        public void run() {
            float z, px, py;
            synchronized (VideoPlacer.this) {
                zoomPending = false;
                z = zoom;
                px = panX;
                py = panY;
            }
            TextureView v = view;
            if (v == null) return;
            int cw = v.getWidth(), ch = v.getHeight();
            if (cw <= 0 || ch <= 0) return;
            Matrix m = new Matrix();
            m.setScale(z, z, cw / 2f, ch / 2f);
            m.postTranslate(px * cw, py * ch);
            v.setTransform(m);
        }
    };

    private final Runnable applier = new Runnable() {
        @Override
        public void run() {
            int cx, cy, cw, ch;
            boolean vis;
            synchronized (VideoPlacer.this) {
                pending = false;
                cx = x;
                cy = y;
                cw = w;
                ch = h;
                vis = visible;
            }
            TextureView v = view;
            if (v == null) return;
            if (cw != lpW || ch != lpH) {
                FrameLayout.LayoutParams lp = new FrameLayout.LayoutParams(cw, ch);
                lp.gravity = 51;
                v.setLayoutParams(lp);
                lpW = cw;
                lpH = ch;
            }
            v.setTranslationX((float) cx);
            v.setTranslationY((float) cy);
            v.setVisibility(vis ? View.VISIBLE : View.INVISIBLE);
        }
    };
}
